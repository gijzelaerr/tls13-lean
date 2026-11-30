import Std.Async.DNS
import Std.Async.TCP
import HaclStar.Hex
import HaclStar.P256
import HaclStar.Sha256
import Tls.Client

/-!
`tls13-s7probe HOST PORT [--sha256] [--hrr-empty | --hrr-p256only] [--aes256 | --no-aes256]`: open an S7CommPlus TLS session to a
Siemens S7-1200/1500 PLC with this package's TLS 1.3 client, entirely over
Lean sockets (no OpenSSL), and report what was negotiated.

1. ISO-on-TCP connect: a TPKT/COTP Connection Request to TSAP
   `SIMATIC-ROOT-HMI`, expecting a Connection Confirm.
2. The S7CommPlus InitSSL request in a COTP Data unit, expecting one Data reply.
3. A TLS 1.3 handshake whose records travel inside COTP Data units, at most
   `maxTlsPerDt` TLS bytes per unit. The client makes its default offer,
   `TLS_AES_256_GCM_SHA384`, `TLS_AES_128_GCM_SHA256`, then
   `TLS_CHACHA20_POLY1305_SHA256`, and X25519 and P-256 key shares.
   `--aes256` is accepted and changes nothing (it used to add AES-256);
   `--no-aes256` leaves AES-256 out, to exercise `TLS_AES_128_GCM_SHA256` and
   the SHA-256 key schedule. The
   certificate chain is **not** validated (PLC certificates are self-signed);
   the server's CertificateVerify signature still is, and the SHA-256 of the leaf
   certificate is printed for comparison.
   Two flags change the first ClientHello's key_share. X25519 and P-256 stay in
   supported_groups either way.
   - `--hrr-empty` (alias `--hrr`) sends an empty key_share, so the PLC must
     answer with a HelloRetryRequest.
   - `--hrr-p256only` sends only the P-256 share, so the PLC either accepts
     P-256 or retries to X25519.
   After a retry the client sends a second ClientHello with the share for the
   group the PLC chose (and its cookie, if any), over the `message_hash`
   transcript.
4. An S7CommPlus CreateObject as application data, printing the first 64 bytes
   of the reply.
5. The negotiated suite and group, whether the server sent a HelloRetryRequest,
   the leaf certificate's SHA-256, and 32 bytes of the RFC 8446 exporter for
   `EXPERIMENTAL-probe`.

The ephemeral keys and ClientHello random come from `IO.getRandomBytes`.
Every step prints a line as it finishes, so a hang shows where it stopped;
wrap the call in `timeout` for unattended runs.
-/

open Std Std.Async Tls

/-- ISO-on-TCP Connection Request, destination TSAP `SIMATIC-ROOT-HMI`. -/
def connectionRequest : String :=
  "030000241fe00000000100c1020600c21053494d415449432d524f4f542d484d49c0010a"

/-- S7CommPlus InitSSL in a COTP Data unit. -/
def initSsl : String :=
  "0300002102f0807201001231000005b30000000000000000300000000072010000"

/-- S7CommPlus CreateObject (184 bytes, sequence number 1) for a NullServerSession,
sent as TLS application data. The same frame as
`s7commplus._session_core.SessionCore._encode_create_object` in the Python
s7commplus package. -/
def createObject : String :=
  "720100b031000004ca0000000100000120360000011d00040000000000a1000000d3821f0000a3816900150a" ++
  "7337636f6d6d706c7573a38221001513313a3a3a362e303a3a7337636f6d6d706c7573a3822800150a733763" ++
  "6f6d6d706c7573a38229001500a3822a00150a7337636f6d6d706c7573a3822b000401a3822c001280c3c901" ++
  "a3822d001500a1000000d3817f0000a38169001515537562736372697074696f6e436f6e7461696e6572a2a2" ++
  "0000000072010000"

def exporterLabel : String := "EXPERIMENTAL-probe"

/-- TLS bytes carried per COTP Data unit. -/
def maxTlsPerDt : Nat := 1000

def log (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

def hex (bytes : ByteArray) : String := HaclStar.Hex.encode bytes

def fail (message : String) : IO α := throw (IO.userError message)

def suiteName : UInt16 → String
  | 0x1301 => "TLS_AES_128_GCM_SHA256"
  | 0x1302 => "TLS_AES_256_GCM_SHA384"
  | 0x1303 => "TLS_CHACHA20_POLY1305_SHA256"
  | other => s!"0x{hex (ByteArray.mk #[(other >>> 8).toUInt8, other.toUInt8])}"

def groupName : Handshake.NamedGroup → String
  | .x25519 => "X25519"
  | .secp256r1 => "P-256"

/-- A TPKT reader over a TCP socket, keeping bytes past the current packet. -/
structure Transport where
  socket : TCP.Socket.Client
  buffered : ByteArray := ByteArray.empty

def Transport.send (t : Transport) (bytes : ByteArray) : IO Unit :=
  (t.socket.send bytes).block

/-- Read one complete TPKT packet (header included). -/
partial def Transport.readTpkt (t : Transport) : IO (Transport × ByteArray) := do
  if t.buffered.size ≥ 4 then
    unless t.buffered.get! 0 == 3 do
      fail s!"not a TPKT packet: {hex (t.buffered.extract 0 8)}"
    let length := (t.buffered.get! 2).toNat * 256 + (t.buffered.get! 3).toNat
    unless length ≥ 7 do
      fail s!"TPKT length {length} is too short"
    if t.buffered.size ≥ length then
      return ({ t with buffered := t.buffered.extract length t.buffered.size },
        t.buffered.extract 0 length)
  let some chunk ← (t.socket.recv? 65536).block
    | fail "the PLC closed the TCP connection"
  Transport.readTpkt { t with buffered := t.buffered ++ chunk }

/-- The payload of a COTP Data unit (`02 f0 80`), or an error for anything else. -/
def dtPayload (tpkt : ByteArray) : IO ByteArray := do
  unless tpkt.size ≥ 7 && tpkt.get! 4 == 2 && tpkt.get! 5 == 0xf0 do
    fail s!"expected a COTP Data unit, got {hex (tpkt.extract 0 (min tpkt.size 16))}"
  return tpkt.extract 7 tpkt.size

/-- Wrap bytes in TPKT + COTP Data units of at most `maxTlsPerDt` payload bytes. -/
def dtFrames (payload : ByteArray) : Array ByteArray := Id.run do
  let mut frames := #[]
  let mut offset := 0
  while offset < payload.size do
    let piece := payload.extract offset (min payload.size (offset + maxTlsPerDt))
    let length := piece.size + 7
    frames := frames.push
      (ByteArray.mk #[3, 0, (length >>> 8).toUInt8, length.toUInt8, 2, 0xf0, 0x80] ++ piece)
    offset := offset + maxTlsPerDt
  return frames

def sendTls (t : Transport) (bytes : ByteArray) : IO Unit := do
  for frame in dtFrames bytes do
    t.send frame

/-- What the probe learns from the plaintext ServerHello as it passes by. -/
structure Observed where
  decoder : Record.Decoder := {}
  serverHello : Option Handshake.ServerHello := none
  helloRetryRequest : Bool := false
  /-- The group (none for a cookie-only retry) and cookie presence of the
  HelloRetryRequest, if one passed. -/
  retry : Option (Option Handshake.NamedGroup × Bool) := none

/-- Inspect plaintext handshake records for the ServerHello or a HelloRetryRequest. -/
def observe (seen : Observed) (tls : ByteArray) : Observed := Id.run do
  if seen.serverHello.isSome then return seen
  match seen.decoder.feed tls with
  | .error _ => return seen
  | .ok (decoder, records) =>
    let mut seen := { seen with decoder }
    for record in records do
      if record.contentType == .handshake && seen.serverHello.isNone then
        if let .ok (message, _) := Handshake.decodeOne record.fragment then
          if Handshake.isHelloRetryRequest message then
            seen := { seen with helloRetryRequest := true }
            if let .ok hrr := Handshake.parseRetryRequest message then
              seen := { seen with retry := some (hrr.selectedGroup,
                hrr.extensions.any (·.extensionType == Handshake.cookieExtension)) }
          else if let .ok hello := Handshake.parseServerHello message then
            seen := { seen with serverHello := some hello }
    return seen

/-- Run TLS until `done`, collecting decrypted application data. -/
partial def pump (t : Transport) (state : Client.State) (seen : Observed)
    (received : ByteArray) (done : Client.State → ByteArray → Bool) :
    IO (Transport × Client.State × Observed × ByteArray) := do
  if done state received then
    return (t, state, seen, received)
  let (t, tpkt) ← t.readTpkt
  let tls ← dtPayload tpkt
  let seen := observe seen tls
  match Client.feedWithFailure state tls with
  | .error failure =>
    if seen.helloRetryRequest then
      log "HRR yes (the server sent a HelloRetryRequest)"
    -- Tell the PLC why, where the error has an alert and keys exist to seal it.
    if let some description := failure.error.fatalAlertDescription? then
      if let .ok output := Client.sealFatalAlert failure.state description then
        sendTls t output.wireBytes
    fail s!"TLS: {failure.error}"
  | .ok output =>
    if !state.helloRetried && output.state.helloRetried then
      log s!"HelloRetryRequest received; ClientHello2 sent ({output.wireBytes.size} TLS bytes)"
    sendTls t output.wireBytes
    pump t output.state seen (received ++ output.plaintext) done

/-- `count` random bytes from the operating system. -/
def random (count : Nat) : IO ByteArray :=
  IO.getRandomBytes count.toUSize

/-- A random P-256 scalar that `HaclStar.P256.publicKey` accepts. -/
partial def randomP256Scalar : IO ByteArray := do
  let scalar ← random 32
  match HaclStar.P256.publicKey scalar with
  | some _ => pure scalar
  | none => randomP256Scalar

def resolve (host : String) (port : UInt16) : IO Std.Net.SocketAddress := do
  let addresses ← (DNS.getAddrInfo host "" (some .ipv4)).block
  let some address := addresses[0]?
    | fail s!"could not resolve {host}"
  match (address : Std.Net.IPAddr) with
  | .v4 addr => pure (Std.Net.SocketAddress.v4 { addr, port })
  | .v6 addr => pure (Std.Net.SocketAddress.v6 { addr, port })

/-- Which key shares the first ClientHello carries. -/
inductive FirstFlight where
  /-- X25519 and P-256 (the default). -/
  | both
  /-- None: the server must send a HelloRetryRequest. -/
  | empty
  /-- P-256 only: the server may accept it or retry to X25519. -/
  | p256Only
  deriving BEq

def FirstFlight.describe : FirstFlight → String
  | .both => ""
  | .empty => ", empty key_share to force a HelloRetryRequest"
  | .p256Only => ", P-256 share only, X25519 advertised"

/-- The client's default cipher suites, or with `noAes256` the default without
`TLS_AES_256_GCM_SHA384`. -/
def offerSuites (noAes256 : Bool) (config : Client.Config) : Client.Config :=
  if noAes256 then
    { config with cipherSuites := config.cipherSuites.filter (· != Handshake.tlsAes256GcmSha384) }
  else config

def probe (host : String) (port : Nat) (flight : FirstFlight) (noAes256 : Bool) : IO Unit := do
    let address ← resolve host port.toUInt16
    let socket ← TCP.Socket.Client.mk
    (socket.connect address).block
    log s!"TCP connected to {host}:{port}"
    let t : Transport := { socket }

    t.send (HaclStar.Hex.decode! connectionRequest)
    let (t, cc) ← t.readTpkt
    unless cc.size ≥ 6 && cc.get! 5 == 0xd0 do
      fail s!"expected COTP Connection Confirm (byte 5 = d0), got {hex cc}"
    log s!"COTP CC {hex cc}"

    t.send (HaclStar.Hex.decode! initSsl)
    let (t, reply) ← t.readTpkt
    let payload ← dtPayload reply
    log s!"InitSSL reply {hex payload}"
    -- S7CommPlus: 72, protocol version, 16-bit length, then the opcode (32 = response).
    unless payload.size ≥ 5 && payload.get! 0 == 0x72 && payload.get! 4 == 0x32 do
      fail "InitSSL reply is not an S7CommPlus response (72 01 <len> 32)"

    let output ← match Client.start (offerSuites noAes256 {
        clientRandom := ← random 32
        x25519Private := ← random 32
        p256Private := some (← randomP256Scalar)
        x25519KeyShare := flight == .both
        p256KeyShare := flight != .empty }) with
      | .ok output => pure output
      | .error error => fail s!"TLS client start: {error}"
    sendTls t output.wireBytes
    log s!"ClientHello sent ({output.wireBytes.size} TLS bytes{flight.describe})"
    let (t, state, seen, _) ← pump t output.state {} .empty fun state _ => state.connected
    log "TLS handshake complete"

    let state ← match Client.sealApplication state (HaclStar.Hex.decode! createObject) with
      | .ok output => sendTls t output.wireBytes; pure output.state
      | .error error => fail s!"TLS application data: {error}"
    let (_, state, _, reply) ← pump t state seen .empty fun _ received => received.size ≥ 4
    log s!"CreateObject reply ({reply.size} bytes) {hex (reply.extract 0 64)}"
    unless reply.size ≥ 5 && reply.get! 0 == 0x72 && reply.get! 4 == 0x32 do
      log "warning: the reply does not start 72 01 <len> 32"

    match seen.serverHello with
    | some hello =>
      log s!"suite {suiteName hello.cipherSuite}"
      log s!"group {groupName hello.selectedGroup}"
    | none => log "suite/group unknown (ServerHello not observed)"
    match seen.retry with
    | some (group, cookie) =>
      log s!"HRR yes, selected {(group.map groupName).getD "none (cookie only)"}, cookie {if cookie then "yes" else "no"}"
    | none => log s!"HRR {if seen.helloRetryRequest || state.helloRetried then "yes" else "no"}"
    if flight == .empty && !state.helloRetried then
      fail "--hrr-empty: the handshake completed without a HelloRetryRequest"
    match state.leafCertificate? with
    | some der => log s!"cert SHA-256 {hex (HaclStar.sha256 der)} ({der.size} bytes DER)"
    | none => log "no leaf certificate"
    match Client.exportKeyingMaterial state exporterLabel 32 with
    | .ok material => log s!"exporter {exporterLabel} {hex material}"
    | .error error => fail s!"TLS exporter: {error}"
    match Client.closeNotify state with
    | .ok output => sendTls t output.wireBytes
    | .error _ => pure ()
    try (socket.shutdown).block catch _ => pure ()

def main (args : List String) : IO UInt32 := do
  -- The fingerprint is always printed; `--sha256` is accepted for scripts that pass it.
  let flags := ["--sha256", "--hrr", "--hrr-empty", "--hrr-p256only", "--aes256", "--no-aes256"]
  let flight : FirstFlight :=
    if args.contains "--hrr-p256only" then .p256Only
    else if args.contains "--hrr-empty" || args.contains "--hrr" then .empty
    else .both
  let positional := args.filter (!flags.contains ·)
  let [host, portText] := positional
    | IO.eprintln "usage: tls13-s7probe HOST PORT [--sha256] [--hrr-empty | --hrr-p256only] [--aes256 | --no-aes256]"
      return 2
  let some port := portText.toNat?
    | IO.eprintln s!"invalid port {portText}"; return 2
  if args.contains "--aes256" && args.contains "--no-aes256" then
    IO.eprintln "--aes256 and --no-aes256 contradict each other"
    return 2
  try
    probe host port flight (args.contains "--no-aes256")
    return 0
  catch error =>
    IO.eprintln s!"tls13-s7probe: {error}"
    return 1
