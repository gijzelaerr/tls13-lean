import Std.Async.TCP
import Std.Time
import HaclStar.Hex
import Tls.Client

/-!
A one-shot socket shell around the sans-I/O TLS client, for manual
interoperability checks against an independent TLS 1.3 server. With OpenSSL:

```
openssl s_server -accept 8443 -tls1_3 -ciphersuites TLS_AES_128_GCM_SHA256 \
  -cert cert.pem -key key.pem
lake exe tls-external-client 8443
```

The client makes its default offer (AES-256-GCM, AES-128-GCM, then
ChaCha20-Poly1305). `--aes256` is accepted and changes nothing (it used to add
AES-256); with `--no-aes256` the client leaves AES-256 out.
With `--p256-only` the first key_share holds only P-256 (X25519 advertised).
With `--empty-key-share` the first key_share is empty (X25519 and P-256 stay in
supported_groups), so every server must retry to the group it prefers.
With `--p256-retry` the client advertises P-256 without a first-flight share,
so a P-256-only server (`-groups P-256`) must answer with a HelloRetryRequest.
With `--mtls` the client authenticates with the `Test/Fixtures/Identity`
client certificate and Ed25519 key when the server sends a CertificateRequest,
and first validates the server's chain against that directory's root for the
host name `localhost`:

```
openssl s_server -accept 8443 -tls1_3 -cert Test/Fixtures/Identity/server.pem   -key Test/Fixtures/Identity/server-key.pem -CAfile Test/Fixtures/Identity/root.pem -Verify 1
lake exe tls-external-client 8443 --mtls
```

It completes the handshake, prints the negotiated record AEAD and 32 bytes of
the RFC 8446 exporter for the label `EXPORTER-tls13-lean-test` (compare with
`openssl s_server ... -keymatexport EXPORTER-tls13-lean-test -keymatexportlen 32`),
sends one line, prints the server's reply, and sends close_notify. The server certificate is not
validated (no `peerAuth`), but its CertificateVerify signature is. The
ephemeral scalars are fixed test values: never use this against a real peer.
-/

open Std
open Std.Async
open Tls

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

private def sendBytes (socket : TCP.Socket.Client) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do
    (socket.send bytes).block

/-- Feed server bytes until `done` holds, accumulating decrypted application data. -/
private partial def pump (socket : TCP.Socket.Client) (state : Client.State)
    (received : ByteArray) (done : Client.State → ByteArray → Bool) :
    IO (Client.State × ByteArray) := do
  if done state received then
    return (state, received)
  let some chunk ← (socket.recv? 16384).block
    | throw (IO.userError "server closed the connection")
  match Client.feed state chunk with
  | .error error => throw (IO.userError s!"TLS client: {error}")
  | .ok output =>
    sendBytes socket output.wireBytes
    pump socket output.state (received ++ output.plaintext) done

private def orThrow [ToString ε] (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: {error}")

/-- The `Test/Fixtures/Identity` client credential, and server verification
against that directory's root for `localhost` (required before a client
certificate is disclosed). -/
private def withFixtureIdentity (config : Client.Config) : IO Client.Config := do
  let dir := "Test/Fixtures/Identity"
  let firstCertificate (name : String) : IO ByteArray := do
    let certificates ← orThrow name
      (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile s!"{dir}/{name}.pem"))
    let some der := certificates[0]? | throw (IO.userError s!"{name}: no certificate")
    pure der
  let clientDer ← firstCertificate "client"
  let rootDer ← firstCertificate "root"
  let root ← orThrow "root" (TLS13.X509.Certificate.decode rootDer)
  -- An Ed25519 PKCS#8 key: the 32-byte seed follows a 16-byte prefix.
  let keyDer ← IO.FS.readBinFile s!"{dir}/client-key.der"
  unless keyDer.size == 48 do
    throw (IO.userError "client-key.der is not an Ed25519 PKCS#8 key")
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  let identity ← orThrow "client identity"
    (Identity.create #[clientDer, rootDer] (keyDer.extract 16 48) .clientAuth now true)
  pure { config with
    identity := some identity
    peerAuth := some { trustStore := { anchors := #[root] }, now, hostname := "localhost" } }

def main (args : List String) : IO Unit := do
  let some port := (args.headD "").toNat?
    | throw (IO.userError "usage: tls-external-client PORT")
  let config : Client.Config := {
    clientRandom := fill 32 0x51
    x25519Private := fill 32 0x52
    p256Private := some (fill 32 0x53)
    p256KeyShare := !(args.contains "--p256-retry" || args.contains "--empty-key-share")
    x25519KeyShare := !(args.contains "--empty-key-share" || args.contains "--p256-only")
    serverName := some "localhost" }
  let config :=
    if args.contains "--no-aes256" then
      { config with
        cipherSuites := config.cipherSuites.filter (· != Handshake.tlsAes256GcmSha384) }
    else config
  let config ← if args.contains "--mtls" then withFixtureIdentity config else pure config
  let output ← match Client.start config with
    | .ok output => pure output
    | .error error => throw (IO.userError s!"TLS client start: {error}")
  let socket ← TCP.Socket.Client.mk
  (socket.connect (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := port.toUInt16 })).block
  sendBytes socket output.wireBytes
  let (state, _) ← pump socket output.state .empty fun state _ => state.connected
  IO.println s!"CONNECTED aead={repr state.aead} hrr={state.helloRetried}"
  match Client.exportKeyingMaterial state "EXPORTER-tls13-lean-test" 32 with
  | .ok material => IO.println s!"EXPORTER {HaclStar.Hex.encode material}"
  | .error error => throw (IO.userError s!"TLS exporter: {error}")
  let line := "hello from tls13-lean\n".toUTF8
  let state ← match Client.sealApplication state line with
    | .ok output => sendBytes socket output.wireBytes; pure output.state
    | .error error => throw (IO.userError s!"TLS application data: {error}")
  let (state, reply) ← pump socket state .empty fun _ received => received.data.contains 10
  IO.println s!"REPLY {String.fromUTF8! reply |>.trimAscii}"
  match Client.closeNotify state with
  | .ok output => sendBytes socket output.wireBytes
  | .error error => throw (IO.userError s!"TLS close_notify: {error}")
  (socket.shutdown).block
