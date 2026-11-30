import HaclStar.Hex
import HaclStar.Sha256
import TLS13.AesGcm
import Tls.Record

/-!
Known-answer tests for the pure-Lean AES-128-GCM (`TLS13.AesGcm`) and for the
record layer's `TLS_AES_128_GCM_SHA256` path:

- the FIPS 197 Appendix C.1 AES-128 block;
- the AES-128 / 96-bit-nonce cases of Go's `crypto/cipher` GCM tests, both
  directions, plus rejection of every single-bit tag flip and a wrong AAD;
- vectors produced by OpenSSL over lengths 0 to 16385, including the TLS
  record maximum and non-multiples of 16;
- the two AES-128-GCM records of RFC 8448 §3: the §7.3 key and IV derived from
  the documented traffic secret, `open` of the documented record, and `seal`
  of the documented payload reproducing the record byte for byte.
-/

open HaclStar

private def h (s : String) : ByteArray :=
  if s == "-" then ByteArray.empty else Hex.decode! s

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def fixtureLines (name : String) : IO (Array (Array String)) := do
  let text ← IO.FS.readFile s!"Test/Fixtures/AesGcm/{name}"
  return (text.splitOn "\n").toArray.filterMap fun line =>
    let line := line.trimAscii.copy
    if line.isEmpty || line.startsWith "#" then none
    else some ((line.splitOn " ").filter (· ≠ "")).toArray

private def flipBit (bytes : ByteArray) (bit : Nat) : ByteArray :=
  bytes.set! (bit / 8) (bytes.get! (bit / 8) ^^^ ((1 : UInt8) <<< (bit % 8).toUInt8))

private def fipsBlock : IO Unit := do
  check "FIPS 197 C.1"
    (Hex.encode (TLS13.AesGcm.encryptBlock (h "000102030405060708090a0b0c0d0e0f")
      (h "00112233445566778899aabbccddeeff")) == "69c4e0d86a7b0430d8cdb78070b4c55a")
  -- AES-256, checked against OpenSSL when the test was written.
  check "FIPS 197 C.3"
    (Hex.encode (TLS13.AesGcm.encryptBlock
      (h "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
      (h "00112233445566778899aabbccddeeff")) == "8ea2b7ca516745bfeafc49904b496089")

private def goVectors (file : String) : IO Nat := do
  let rows ← fixtureLines file
  for row in rows, i in [0:rows.size] do
    let #[key, nonce, plaintext, aad, result] := row
      | throw (IO.userError s!"{file} row {i}: expected 5 fields")
    let (key, nonce, plaintext, aad, result) := (h key, h nonce, h plaintext, h aad, h result)
    check s!"{file} {i}: encrypt"
      (TLS13.AesGcm.encrypt key nonce aad plaintext == result)
    check s!"{file} {i}: decrypt"
      (TLS13.AesGcm.decrypt key nonce aad result == some plaintext)
    for bit in [8 * (result.size - 16):8 * result.size] do
      check s!"{file} {i}: tag bit {bit} flip accepted"
        (TLS13.AesGcm.decrypt key nonce aad (flipBit result bit) == none)
    check s!"{file} {i}: wrong AAD accepted"
      (TLS13.AesGcm.decrypt key nonce (aad.push 0) result == none)
  return rows.size

/-- `plaintext[j] = (7 * seed + 13 * j + j / 256) mod 256`, as in the fixture. -/
private def pattern (seed length : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := length) fun j => (7 * seed + 13 * j.val + j.val / 256).toUInt8)

private def opensslVectors (file : String) : IO Nat := do
  let rows ← fixtureLines file
  for row in rows, i in [0:rows.size] do
    let #[key, nonce, ptLen, aadLen, seed, digest] := row
      | throw (IO.userError s!"{file} row {i}: expected 6 fields")
    let some ptLen := ptLen.toNat? | throw (IO.userError s!"row {i}: length")
    let some aadLen := aadLen.toNat? | throw (IO.userError s!"row {i}: aad length")
    let some seed := seed.toNat? | throw (IO.userError s!"row {i}: seed")
    let plaintext := pattern seed ptLen
    let aad := pattern (seed + 1) aadLen
    let sealed := TLS13.AesGcm.encrypt (h key) (h nonce) aad plaintext
    check s!"{file} {i} ({ptLen} bytes): ciphertext differs from OpenSSL"
      (sealed.size == ptLen + 16 && Hex.encode (sha256 sealed) == digest)
    check s!"{file} {i}: decrypt"
      (TLS13.AesGcm.decrypt (h key) (h nonce) aad sealed == some plaintext)
  return rows.size

private def rfc8448Records : IO Nat := do
  let rows ← fixtureLines "rfc8448-records.txt"
  for row in rows do
    let #[name, secret, key, iv, record, payload] := row
      | throw (IO.userError "rfc8448-records.txt: expected 6 fields")
    let keys ← match Tls.Record.deriveTrafficKeys .aes128Gcm (h secret) with
      | .ok keys => pure keys
      | .error e => throw (IO.userError s!"{name}: deriveTrafficKeys: {e}")
    check s!"{name}: §7.3 key" (keys.key == h key)
    check s!"{name}: §7.3 iv" (keys.iv == h iv)
    let wire := h record
    let raw : Tls.Record.RawRecord :=
      { contentType := .applicationData
        legacyVersion := Tls.Record.legacyRecordVersion
        fragment := wire.extract Tls.Record.headerLength wire.size }
    match Tls.Record.open keys raw with
    | .error e => throw (IO.userError s!"{name}: open: {e}")
    | .ok (next, plaintext) =>
      check s!"{name}: opened payload" (plaintext.fragment == h payload)
      check s!"{name}: opened content type" (plaintext.contentType == .handshake)
      check s!"{name}: open advanced once" (next.seq == 1)
    match Tls.Record.seal keys .handshake (h payload) with
    | .error e => throw (IO.userError s!"{name}: seal: {e}")
    | .ok (_, sealed) => check s!"{name}: seal reproduces the RFC record" (sealed == wire)
    let tampered := { raw with fragment := flipBit raw.fragment 0 }
    check s!"{name}: tampered record opened"
      (match Tls.Record.open keys tampered with
        | .error .authenticationFailed => true
        | _ => false)
  return rows.size

private def misuse : IO Unit := do
  let key := h "000102030405060708090a0b0c0d0e0f"
  let nonce := h "000102030405060708090a0b"
  check "15-byte key accepted" (TLS13.AesGcm.encrypt (key.extract 0 15) nonce .empty .empty == .empty)
  check "11-byte nonce accepted" (TLS13.AesGcm.encrypt key (nonce.extract 0 11) .empty .empty == .empty)
  check "input shorter than the tag accepted"
    (TLS13.AesGcm.decrypt key nonce .empty (ByteArray.mk (Array.replicate 15 0)) == none)

def main : IO Unit := do
  fipsBlock
  let go ← goVectors "go-gcm.txt"
  let go256 ← goVectors "go-gcm-256.txt"
  let openssl ← opensslVectors "openssl-gcm.txt"
  let openssl256 ← opensslVectors "openssl-gcm-256.txt"
  let rfc ← rfc8448Records
  misuse
  IO.println s!"AES-GCM: FIPS 197, {go} + {go256} Go, {openssl} + {openssl256} OpenSSL (AES-128 + AES-256) and {rfc} RFC 8448 vectors passed"
