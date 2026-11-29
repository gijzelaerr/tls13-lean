import Std.Async.TCP
import Tls.Client

/-!
A one-shot socket shell around the sans-I/O TLS client, for manual
interoperability checks against an independent TLS 1.3 server. With OpenSSL:

```
openssl s_server -accept 8443 -tls1_3 -ciphersuites TLS_AES_128_GCM_SHA256 \
  -cert cert.pem -key key.pem -rev
lake exe tls-external-client 8443
```

It completes the handshake, sends one line, prints the server's reply and the
negotiated record AEAD, and sends close_notify. The server certificate is not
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

def main (args : List String) : IO Unit := do
  let some port := (args.headD "").toNat?
    | throw (IO.userError "usage: tls-external-client PORT")
  let output ← match Client.start {
      clientRandom := fill 32 0x51
      x25519Private := fill 32 0x52
      p256Private := some (fill 32 0x53)
      serverName := some "localhost" } with
    | .ok output => pure output
    | .error error => throw (IO.userError s!"TLS client start: {error}")
  let socket ← TCP.Socket.Client.mk
  (socket.connect (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := port.toUInt16 })).block
  sendBytes socket output.wireBytes
  let (state, _) ← pump socket output.state .empty fun state _ => state.connected
  IO.println s!"CONNECTED aead={repr state.aead}"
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
