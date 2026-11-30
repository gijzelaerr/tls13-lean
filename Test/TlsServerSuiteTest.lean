import HaclStar.Hex
import Tls.Client
import Tls.Server

/-!
Server cipher-suite selection, driven client ↔ server with no sockets.

- The client's default offer is AES-256-GCM, AES-128-GCM, ChaCha20-Poly1305,
  in that order.
- The server's preference order (`Server.Config.cipherSuites`) decides: the
  default (ChaCha20-Poly1305 first) negotiates ChaCha20-Poly1305 with this
  client. AES-128-only or AES-128-first selects `TLS_AES_128_GCM_SHA256`, and
  application data flows both ways under it. A server preferring AES-256-GCM
  selects `TLS_AES_256_GCM_SHA384` from the default offer, with and without a
  HelloRetryRequest; without AES-256 in the offer it falls back to
  AES-128-GCM.
- After a HelloRetryRequest the suite chosen for the first ClientHello is the
  one in the ServerHello (the client shares no X25519 in its first flight, so
  this server, which prefers X25519, must retry).
- With no suite in common the server refuses the ClientHello.
-/

open Tls

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

private def clientResult (label : String) (result : Except Client.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: client: {error}")

private def serverResult (label : String) (result : Except Server.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: server: {error}")

/-- Run the handshake to completion, alternating flights. -/
private def handshake (label : String) (clientConfig : Client.Config)
    (serverConfig : Server.Config) : IO (Client.State × Server.State) := do
  let start ← clientResult label (Client.start clientConfig)
  let mut client := start.state
  let mut server := Server.start serverConfig
  let mut toServer := start.wireBytes
  for _ in [0:6] do
    if client.connected && server.connected then break
    let s ← serverResult label (Server.feed server toServer)
    server := s.state
    if s.wireBytes.isEmpty then break
    let c ← clientResult label (Client.feed client s.wireBytes)
    client := c.state
    toServer := c.wireBytes
  unless client.connected && server.connected do
    throw (IO.userError s!"{label}: handshake did not complete")
  return (client, server)

/-- One application record each way. -/
private def exchange (label : String) (client : Client.State) (server : Server.State) :
    IO Unit := do
  let up ← clientResult label (Client.sealApplication client "ping".toUTF8)
  let atServer ← serverResult label (Server.feed server up.wireBytes)
  check s!"{label}: server read {atServer.plaintext.size} bytes" (atServer.plaintext == "ping".toUTF8)
  let down ← serverResult label (Server.sealApplication atServer.state "pong".toUTF8)
  let atClient ← clientResult label (Client.feed up.state down.wireBytes)
  check s!"{label}: client read {atClient.plaintext.size} bytes" (atClient.plaintext == "pong".toUTF8)

/-- The client asks for a KeyUpdate with `update_requested`; the server answers
with its own. Both directions then move to the RFC 8446 §7.2 successor
secrets (48 bytes under SHA-384), and application data must still flow. -/
private def keyUpdate (label : String) (client : Client.State) (server : Server.State) :
    IO (Client.State × Server.State) := do
  let some keys := client.writeKeys? | throw (IO.userError s!"{label}: no client write keys")
  let message ← match Handshake.encodeKeyUpdate .updateRequested with
    | .ok message => pure message
    | .error error => throw (IO.userError error)
  let (advanced, wire) ← match Record.«seal» keys .handshake message.encoded with
    | .ok sealed => pure sealed
    | .error error => throw (IO.userError s!"{label}: seal KeyUpdate: {error}")
  let updated ← match advanced.update with
    | .ok updated => pure updated
    | .error error => throw (IO.userError s!"{label}: update: {error}")
  check s!"{label}: updated secret has the suite's hash length"
    (updated.secret.size == keys.aead.hash.length)
  let atServer ← serverResult label (Server.feed server wire)
  check s!"{label}: server sent no KeyUpdate response" (!atServer.wireBytes.isEmpty)
  let atClient ← clientResult label
    (Client.feed { client with writeKeys? := some updated } atServer.wireBytes)
  return (atClient.state, atServer.state)

def main : IO Unit := do
  let pem ← IO.FS.readFile "Test/Fixtures/Tls/server_cert.pem"
  let certificates ← match TLS13.X509.PEM.decodeCertificates pem with
    | .ok certificates => pure certificates
    | .error error => throw (IO.userError s!"fixture: {error}")
  let some certificateDer := certificates[0]? | throw (IO.userError "no fixture certificate")
  let signingKey := HaclStar.Hex.decode!
    "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be"
  let clientConfig : Client.Config := {
    clientRandom := fill 32 0x11
    x25519Private := fill 32 0x22
    serverName := some "localhost" }
  let serverConfig : Server.Config := {
    serverRandom := fill 32 0x33
    x25519Private := fill 32 0x44
    certificateChain := #[certificateDer]
    signingKey }

  check "default client offer is not AES-256-GCM, AES-128-GCM, ChaCha20-Poly1305"
    (clientConfig.cipherSuites == #[Handshake.tlsAes256GcmSha384,
      Handshake.tlsAes128GcmSha256, Handshake.tlsChaCha20Poly1305Sha256])
  let (client, server) ← handshake "default preference" clientConfig serverConfig
  check "default server preference did not select ChaCha20-Poly1305"
    (server.cipherSuiteSelected == some Handshake.tlsChaCha20Poly1305Sha256 &&
      client.aead == .chacha20Poly1305)
  exchange "default preference" client server

  for (label, suites) in [("AES-only", #[Handshake.tlsAes128GcmSha256]),
      ("AES first", #[Handshake.tlsAes128GcmSha256, Handshake.tlsChaCha20Poly1305Sha256])] do
    let (client, server) ← handshake label clientConfig { serverConfig with cipherSuites := suites }
    check s!"{label}: did not select TLS_AES_128_GCM_SHA256"
      (server.cipherSuiteSelected == some Handshake.tlsAes128GcmSha256 &&
        client.aead == .aes128Gcm)
    exchange label client server

  -- The client shares only P-256 but advertises X25519; this server prefers
  -- X25519, so it retries, and the AES suite chosen then must carry through.
  let (client, server) ← handshake "retry"
    { clientConfig with
      p256Private := some (fill 32 0x53), x25519KeyShare := false, p256KeyShare := true }
    { serverConfig with cipherSuites := #[Handshake.tlsAes128GcmSha256] }
  check "retry: no HelloRetryRequest" client.helloRetried
  check "retry: suite or group changed across the HelloRetryRequest"
    (server.cipherSuiteSelected == some Handshake.tlsAes128GcmSha256 &&
      client.aead == .aes128Gcm && server.groupSelected == some .x25519)
  exchange "retry" client server

  -- TLS_AES_256_GCM_SHA384: the SHA-384 key schedule end to end, a KeyUpdate
  -- at 48 bytes, and a HelloRetryRequest whose message_hash is SHA-384.
  let aes256Client := { clientConfig with
    cipherSuites := #[Handshake.tlsAes256GcmSha384, Handshake.tlsAes128GcmSha256] }
  let aes256Server := { serverConfig with cipherSuites := #[Handshake.tlsAes256GcmSha384] }
  let (client, server) ← handshake "AES-256" aes256Client aes256Server
  check "AES-256: did not select TLS_AES_256_GCM_SHA384"
    (server.cipherSuiteSelected == some Handshake.tlsAes256GcmSha384 &&
      client.aead == .aes256Gcm && client.aead.hash == .sha384)
  check "AES-256: exporter length"
    (match Client.exportKeyingMaterial client "EXPORTER-tls13-lean-test" 48 with
      | .ok material => material.size == 48
      | .error _ => false)
  exchange "AES-256" client server
  let (client, server) ← keyUpdate "AES-256 KeyUpdate" client server
  exchange "AES-256 after KeyUpdate" client server
  let (client, server) ← handshake "AES-256 retry"
    { aes256Client with
      p256Private := some (fill 32 0x53), x25519KeyShare := false, p256KeyShare := true }
    aes256Server
  check "AES-256 retry: no HelloRetryRequest" client.helloRetried
  check "AES-256 retry: suite changed across the HelloRetryRequest"
    (server.cipherSuiteSelected == some Handshake.tlsAes256GcmSha384 && client.aead == .aes256Gcm)
  exchange "AES-256 retry" client server

  -- The default offer against a server that prefers AES-256-GCM, with and
  -- without a HelloRetryRequest.
  let plcServer := { serverConfig with
    cipherSuites := #[Handshake.tlsAes256GcmSha384, Handshake.tlsAes128GcmSha256] }
  let (client, server) ← handshake "default offer, AES-256 server" clientConfig plcServer
  check "default offer, AES-256 server: did not select TLS_AES_256_GCM_SHA384"
    (server.cipherSuiteSelected == some Handshake.tlsAes256GcmSha384 &&
      client.aead == .aes256Gcm && !client.helloRetried)
  exchange "default offer, AES-256 server" client server
  let (client, server) ← handshake "default offer, AES-256 server, retry"
    { clientConfig with
      p256Private := some (fill 32 0x53), x25519KeyShare := false, p256KeyShare := false }
    plcServer
  check "default offer, AES-256 server, retry: no HelloRetryRequest" client.helloRetried
  check "default offer, AES-256 server, retry: did not select TLS_AES_256_GCM_SHA384"
    (server.cipherSuiteSelected == some Handshake.tlsAes256GcmSha384 && client.aead == .aes256Gcm)
  exchange "default offer, AES-256 server, retry" client server
  -- Leaving AES-256 out falls back to AES-128-GCM against the same server.
  let (client, server) ← handshake "no AES-256 offer"
    { clientConfig with
      cipherSuites := #[Handshake.tlsAes128GcmSha256, Handshake.tlsChaCha20Poly1305Sha256] }
    plcServer
  check "no AES-256 offer: did not fall back to TLS_AES_128_GCM_SHA256"
    (server.cipherSuiteSelected == some Handshake.tlsAes128GcmSha256 && client.aead == .aes128Gcm)

  -- An offer the client cannot run is refused before anything is sent.
  match Client.start { clientConfig with cipherSuites := #[0x1304] } with
  | .error (.invalidCipherSuites _) => pure ()
  | _ => throw (IO.userError "client offered an unsupported suite")

  let start ← clientResult "no common suite" (Client.start { clientConfig with
    cipherSuites := #[Handshake.tlsAes128GcmSha256, Handshake.tlsChaCha20Poly1305Sha256] })
  match Server.feed (Server.start { serverConfig with cipherSuites := #[0x1302] })
      start.wireBytes with
  | .error .noSupportedCipherSuite => pure ()
  | .error error => throw (IO.userError s!"no common suite: wrong error {error}")
  | .ok _ => throw (IO.userError "no common suite: accepted")

  IO.println "cipher-suite selection: default offer, preference, AES-128-GCM, AES-256-GCM-SHA384 (KeyUpdate, retry), refusals passed"
