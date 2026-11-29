import HaclStar.Hex
import HaclStar.Hkdf
import HaclStar.Hmac
import HaclStar.Sha256

/-!
Known-answer tests for the SHA-384 bindings used by `TLS_AES_256_GCM_SHA384`:

- HMAC-SHA384 against RFC 4231 (cases 1, 2, 4, 6 and 7);
- HKDF-SHA384 extract and expand against OpenSSL, from empty inputs to the
  12240-byte (255 × 48) maximum, and refusal one byte above it.
-/

open HaclStar

private def h (s : String) : ByteArray :=
  if s == "-" then ByteArray.empty else Hex.decode! s

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def rows (name : String) : IO (Array (Array String)) := do
  let text ← IO.FS.readFile s!"Test/Fixtures/Sha384/{name}"
  return (text.splitOn "\n").toArray.filterMap fun line =>
    let line := line.trimAscii.copy
    if line.isEmpty || line.startsWith "#" then none
    else some ((line.splitOn " ").filter (· ≠ "")).toArray

def main : IO Unit := do
  let hmacRows ← rows "rfc4231-hmac-sha384.txt"
  for row in hmacRows do
    let #[case, key, data, mac] := row | throw (IO.userError "rfc4231: expected 4 fields")
    check s!"RFC 4231 case {case}: HMAC-SHA384" (Hex.encode (hmacSha384 (h key) (h data)) == mac)
  let hkdfRows ← rows "openssl-hkdf-sha384.txt"
  for row in hkdfRows, i in [0:hkdfRows.size] do
    let #[salt, ikm, info, length, prk, okm] := row
      | throw (IO.userError "openssl-hkdf-sha384: expected 6 fields")
    let some length := length.toNat? | throw (IO.userError "length")
    let gotPrk := Hkdf.extractSha384 (h salt) (h ikm)
    check s!"HKDF-SHA384 {i}: extract" (Hex.encode gotPrk == prk)
    let gotOkm := Hkdf.expandSha384 gotPrk (h info) length.toUInt32
    let okmOk :=
      if okm.startsWith "sha256:" then
        gotOkm.size == length && "sha256:" ++ Hex.encode (sha256 gotOkm) == okm
      else Hex.encode gotOkm == okm
    check s!"HKDF-SHA384 {i}: expand ({length} bytes)" okmOk
  check "HKDF-SHA384 expand above 255 × 48 bytes accepted"
    (Hkdf.expandSha384 (h (String.ofList (List.replicate 96 '0'))) ByteArray.empty 12241).isEmpty
  IO.println s!"SHA-384: {hmacRows.size} RFC 4231 HMAC and {hkdfRows.size} OpenSSL HKDF vectors passed"
