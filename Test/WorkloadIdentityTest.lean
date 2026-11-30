import Tls.Client
import Tls.Server

open Tls

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def get [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def rejected (label : String) (result : Except ε α) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError (label ++ " unexpectedly succeeded"))

private def load (name : String) : IO (ByteArray × TLS13.X509.Certificate) := do
  let pem ← IO.FS.readFile s!"Test/Fixtures/Identity/{name}.pem"
  let certs ← get (TLS13.X509.PEM.decodeCertificates pem)
  let der := certs[0]!
  pure (der, ← get (TLS13.X509.Certificate.decode der))

private def key (name : String) : IO ByteArray := do
  let der ← IO.FS.readBinFile s!"Test/Fixtures/Identity/{name}-key.der"
  check "test key is an Ed25519 PKCS8 seed" (der.size == 48)
  pure (der.extract 16 48)

private def bytes (value : UInt8) : ByteArray := ByteArray.mk (Array.replicate 32 value)

/-- Drive a client and a server to completion, alternating flights, so a
HelloRetryRequest round trip fits too. -/
private def handshake (label : String) (client : Client.Config) (server : Server.Config) :
    IO (Client.State × Server.State) := do
  let start ← get (Client.start client)
  let mut client := start.state
  let mut server := Server.start server
  let mut toServer := start.wireBytes
  for _ in [0:6] do
    if client.connected && server.connected then break
    let s ← get (Server.feed server toServer)
    server := s.state
    if server.connected || s.wireBytes.isEmpty then break
    let c ← get (Client.feed client s.wireBytes)
    client := c.state
    toServer := c.wireBytes
  unless client.connected && server.connected do
    throw (IO.userError s!"{label}: handshake did not complete")
  pure (client, server)

/-- Client authentication under `TLS_AES_256_GCM_SHA384`: CertificateRequest,
the client Certificate and CertificateVerify, and both Finished messages run
on SHA-384. The client's authentication flight is decrypted and compared with
one computed here directly from HACL\* SHA-384 and HMAC-SHA384, and the server
refuses a CertificateVerify or Finished computed with SHA-256 instead. -/
private def sha384ClientAuthentication (config : Client.Config) (server : Server.Config)
    (clientDer rootDer clientKey : ByteArray) : IO Unit := do
  let config := { config with
    cipherSuites := #[Handshake.tlsAes256GcmSha384, Handshake.tlsAes128GcmSha256] }
  let server := { server with cipherSuites := #[Handshake.tlsAes256GcmSha384] }
  -- End to end, with and without a HelloRetryRequest (an empty first key_share
  -- makes the server retry to X25519, so CH1 enters the transcript as a
  -- SHA-384 message_hash).
  for (label, retry) in [("SHA-384 mTLS", false), ("SHA-384 mTLS after HelloRetryRequest", true)] do
    let (client, connected) ← handshake label
      (if retry then { config with x25519KeyShare := false } else config) server
    check s!"{label}: suite" (client.aead == .aes256Gcm &&
      connected.cipherSuiteSelected == some Handshake.tlsAes256GcmSha384)
    check s!"{label}: HelloRetryRequest" (client.helloRetried == retry)
    check s!"{label}: client chain" (connected.peerCertificates.size == 2 &&
      connected.peerCertificates[0]!.encoded == clientDer)
    let request ← get (Client.sealApplication client "sha384 request".toUTF8)
    let delivered ← get (Server.feed connected request.wireBytes)
    check s!"{label}: application data" (delivered.plaintext == "sha384 request".toUTF8)
    let reply ← get (Server.sealApplication delivered.state "sha384 reply".toUTF8)
    let received ← get (Client.feed request.state reply.wireBytes)
    check s!"{label}: reply" (received.plaintext == "sha384 reply".toUTF8)

  -- The server flight, then the authentication flight recomputed by hand.
  let hello ← get (Client.start config)
  let flight ← get (Server.feed (Server.start server) hello.wireBytes)
  let waiting := flight.state
  let some clientSecret := waiting.clientHandshakeSecret?
    | throw (IO.userError "SHA-384 mTLS: no client handshake traffic secret")
  check "SHA-384 mTLS: 48-byte client handshake traffic secret" (clientSecret.size == 48)
  let readKeys := waiting.readKeys?.getD default
  let certificate ← get (Handshake.encodeClientCertificate #[clientDer, rootDer])
  let throughCertificate := waiting.transcript ++ certificate.encoded
  let certificateVerify (transcriptHash : ByteArray) : IO Handshake.Message := do
    let content ← get (TLS13.X509.Signature.clientCertificateVerifyContent transcriptHash)
    get (Handshake.encodeCertificateVerify Handshake.ed25519
      (HaclStar.Signature.ed25519Sign clientKey content))
  let verify384 ← certificateVerify (HaclStar.sha384 throughCertificate)
  let verify256 ← certificateVerify (HaclStar.sha256 throughCertificate)
  let throughVerify := throughCertificate ++ verify384.encoded
  let finished384 ← get (Handshake.encodeFinished (HaclStar.hmacSha384
    (TLS13.KeySchedule.expandLabel .sha384 clientSecret "finished" .empty 48)
    (HaclStar.sha384 throughVerify)))
  let finished256 ← get (Handshake.encodeFinished (HaclStar.hmacSha256
    (TLS13.KeySchedule.expandLabel .sha256 clientSecret "finished" .empty 32)
    (HaclStar.sha256 throughVerify)))
  check "SHA-384 mTLS: 48-byte Finished" (finished384.body.size == 48)
  let expected := certificate.encoded ++ verify384.encoded ++ finished384.encoded

  -- What the client sent, decrypted with the server's read keys.
  let response ← get (Client.feed hello.state flight.wireBytes)
  check "SHA-384 mTLS: client connected" response.state.connected
  let (_, records) ← get (({} : Record.Decoder).feed response.wireBytes)
  let mut keys := readKeys
  let mut sent := ByteArray.empty
  for record in records do
    if record.contentType == .applicationData then
      let (next, plaintext) ← get (Record.«open» keys record)
      keys := next
      check "SHA-384 mTLS: client flight is handshake" (plaintext.contentType == .handshake)
      sent := sent ++ plaintext.fragment
  check "SHA-384 mTLS: client Certificate, CertificateVerify and Finished differ from SHA-384"
    (sent == expected)

  let sealFlight (messages : ByteArray) : IO ByteArray := do
    let (_, wire) ← get (Record.«seal» readKeys .handshake messages)
    pure wire
  let accepted ← get (Server.feed waiting (← sealFlight expected))
  check "SHA-384 mTLS: hand-computed flight" (accepted.state.connected &&
    accepted.state.peerCertificates.size == 2)
  rejected "SHA-384 mTLS: CertificateVerify over a SHA-256 transcript hash"
    (Server.feed waiting (← sealFlight
      (certificate.encoded ++ verify256.encoded ++ finished384.encoded)))
  rejected "SHA-384 mTLS: Finished computed with SHA-256"
    (Server.feed waiting (← sealFlight
      (certificate.encoded ++ verify384.encoded ++ finished256.encoded)))

def main : IO Unit := do
  let (rootDer, root) ← load "root"
  let (clientDer, clientCert) ← load "client"
  let (rotatedDer, _) ← load "rotated"
  let (serverDer, _) ← load "server"
  let clientKey ← key "client"
  let rotatedKey ← key "rotated"
  let serverKey ← key "server"
  let now := clientCert.tbsCertificate.validity.notBefore.unixSeconds + 3600
  let client ← get (Identity.create #[clientDer, rootDer] clientKey .clientAuth now true)
  let rotated ← get (Identity.create #[rotatedDer, rootDer] rotatedKey .clientAuth now true)
  rejected "wrong identity role" (Identity.create #[clientDer] clientKey .serverAuth now)
  rejected "mismatched private key" (Identity.create #[clientDer] rotatedKey .clientAuth now)
  rejected "expired local identity" (Identity.create #[clientDer] clientKey .clientAuth (now + 400000000))
  rejected "empty identity" (Identity.create #[] clientKey .clientAuth now)
  let trust : TLS13.X509.Chain.TrustStore := { anchors := #[root] }
  let _ ← get (TLS13.X509.Chain.validate now clientCert #[] trust 10 128 .clientAuth true)
  rejected "clientAuth certificate as server" (TLS13.X509.Chain.validate now clientCert #[] trust)
  let store ← IdentityStore.create client
  let old ← store.snapshot
  let generation ← store.rotate rotated
  let fresh ← store.snapshot
  check "rotation generation" (generation == 1 && fresh.generation == 1 && old.generation == 0)
  check "rotation retains coherent old snapshot" (old.identity.certificateChain[0]! == clientDer &&
    old.identity.signingKey == clientKey && fresh.identity.certificateChain[0]! == rotatedDer &&
    fresh.identity.signingKey == rotatedKey)
  let tasks ← (List.range 16).mapM fun worker => IO.asTask do
    let mut previous := 0
    for index in [:100] do
      let _ ← store.rotate (if (worker + index) % 2 == 0 then client else rotated)
      let snapshot ← store.snapshot
      check "concurrent snapshots never regress" (snapshot.generation ≥ previous)
      previous := snapshot.generation
      check "concurrent rotation never mixes key and certificate"
        ((snapshot.identity.certificateChain[0]! == clientDer && snapshot.identity.signingKey == clientKey) ||
         (snapshot.identity.certificateChain[0]! == rotatedDer && snapshot.identity.signingKey == rotatedKey))
  for task in tasks do
    match task.get with
    | .ok () => pure ()
    | .error error => throw error
  check "all concurrent rotations retained" ((← store.snapshot).generation == 1601)

  let config : Client.Config := {
    clientRandom := bytes 1
    x25519Private := bytes 2
    identity := some old.identity
    peerAuth := some { trustStore := trust, now, hostname := "localhost" } }
  let server : Server.Config := {
    serverRandom := bytes 3
    x25519Private := bytes 4
    certificateChain := #[serverDer, rootDer]
    signingKey := serverKey
    clientAuth := some { trustStore := trust, now } }
  let hello ← get (Client.start config)
  rejected "identity without server verification" (Client.start { config with peerAuth := none })
  let flight ← get (Server.feed (Server.start server) hello.wireBytes)
  let untrustedServer ← get (Client.start { config with
    peerAuth := some { trustStore := { anchors := #[] }, now, hostname := "localhost" } })
  rejected "untrusted server before client credential disclosure"
    (Client.feed untrustedServer.state flight.wireBytes)
  let wrongHostname ← get (Client.start { config with
    peerAuth := some { trustStore := trust, now, hostname := "elsewhere.invalid" } })
  rejected "wrong server hostname before credential disclosure"
    (Client.feed wrongHostname.state flight.wireBytes)
  let response ← get (Client.feed hello.state flight.wireBytes)
  check "client connected and cleared credentials" (response.state.connected && response.state.identity.isNone)
  let completed ← get (Server.feed flight.state response.wireBytes)
  check "mutually authenticated server" (completed.state.connected &&
    completed.state.peerCertificates.size == 2 &&
    completed.state.peerCertificates[0]!.encoded == clientDer)
  check "server clears handshake secret/transcript" (completed.state.clientHandshakeSecret?.isNone &&
    completed.state.transcript.isEmpty && completed.state.clientAuth.isNone)
  let request ← get (Client.sealApplication response.state "authenticated request".toUTF8)
  let delivered ← get (Server.feed completed.state request.wireBytes)
  check "application data after mTLS" (delivered.plaintext == "authenticated request".toUTF8)
  -- Transport chunk fragmentation cannot skip or duplicate authentication.
  let mut fragmented := flight.state
  for octet in response.wireBytes do
    fragmented := (← get (Server.feed fragmented (ByteArray.mk #[octet]))).state
  check "one-byte fragmented mTLS" (fragmented.connected && fragmented.peerCertificates.size == 2)

  let noIdentity ← get (Client.start { config with identity := none })
  let required ← get (Server.feed (Server.start server) noIdentity.wireBytes)
  let emptyCertificate ← get (Client.feed noIdentity.state required.wireBytes)
  rejected "required client certificate" (Server.feed required.state emptyCertificate.wireBytes)
  let optional ← get (Server.feed (Server.start { server with
    clientAuth := some { trustStore := trust, now, required := false } }) noIdentity.wireBytes)
  let noCertificate ← get (Client.feed noIdentity.state optional.wireBytes)
  let anonymous ← get (Server.feed optional.state noCertificate.wireBytes)
  check "optional client authentication" (anonymous.state.connected && anonymous.state.peerCertificates.isEmpty)

  let untrusted ← get (Server.feed (Server.start { server with
    clientAuth := some { trustStore := { anchors := #[] }, now } }) hello.wireBytes)
  let untrustedResponse ← get (Client.feed hello.state untrusted.wireBytes)
  rejected "untrusted client chain" (Server.feed untrusted.state untrustedResponse.wireBytes)
  let expired ← get (Server.feed (Server.start { server with
    clientAuth := some { trustStore := trust, now := now + 400000000 } }) hello.wireBytes)
  let expiredResponse ← get (Client.feed hello.state expired.wireBytes)
  rejected "expired peer chain" (Server.feed expired.state expiredResponse.wireBytes)

  let skipped ← get (Handshake.encodeFinished (required.state.expectedClientFinished?.getD .empty))
  let (_, skipWire) ← get (Record.«seal» (required.state.readKeys?.getD default) .handshake skipped.encoded)
  rejected "Finished without required client proof" (Server.feed required.state skipWire)
  let requestMessage ← get Handshake.encodeCertificateRequest
  let parsedRequest ← get (Handshake.parseCertificateRequest requestMessage)
  check "CertificateRequest codec" (parsedRequest.signatureAlgorithms == #[Handshake.ed25519])
  rejected "duplicate CertificateRequest" (Client.processHandshakeBuffer { hello.state with
    phase := .waitingCertificate, certificateRequested := true
    handshakeBuffered := requestMessage.encoded })
  let clientContent ← get (TLS13.X509.Signature.clientCertificateVerifyContent (bytes 5))
  let serverContent ← get (TLS13.X509.Signature.serverCertificateVerifyContent (bytes 5))
  check "role-separated CertificateVerify" (clientContent != serverContent)
  let badSignature := HaclStar.Signature.ed25519Sign clientKey serverContent
  check "reject reflected server signature" (!TLS13.X509.Signature.verifyClientCertificateVerify
    clientCert.tbsCertificate.subjectPublicKeyInfo (bytes 5) badSignature)
  sha384ClientAuthentication config server clientDer rootDer clientKey
  IO.println "workload identity: purpose, trust, mTLS (SHA-256 and SHA-384), fragmentation, rotation, and negative tests passed"
