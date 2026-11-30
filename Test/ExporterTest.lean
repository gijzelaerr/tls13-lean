import HaclStar.Hex
import HaclStar.Sha256
import TLS13.KeySchedule
import Tls.Client

/-!
RFC 8446 §7.5 exporter checks.

- `TLS13.KeySchedule.exporter` against `SSL_export_keying_material` output from
  OpenSSL with no context, given the `EXPORTER_SECRET` from its key log.
- `Tls.Client.exportKeyingMaterial` refuses a connection that is not
  established. The established path is checked live against
  `openssl s_server -keymatexport` by the `lake` workflow.

`Test/HaclKat.lean` checks the exporter master secret itself against RFC 8448.
-/

open HaclStar

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

private def opensslVectors (file : String) (hash : TLS13.KeySchedule.Hash) : IO Nat := do
  let text ← IO.FS.readFile s!"Test/Fixtures/Exporter/{file}"
  let rows := (text.splitOn "\n").filter fun line =>
    let line := line.trimAscii.copy
    !line.isEmpty && !line.startsWith "#"
  for line in rows, i in [0:rows.length] do
    let fields := (line.trimAscii.copy.splitOn " ").filter (· ≠ "")
    let [secret, label, length, expected] := fields
      | throw (IO.userError s!"{file} row {i}: expected 4 fields")
    let some length := length.toNat? | throw (IO.userError s!"row {i}: length")
    let got := TLS13.KeySchedule.exporter hash (Hex.decode! secret) label
      (hash.digest ByteArray.empty) (hash.digest ByteArray.empty) length
    check s!"exporter {i} ({label}, {length}): got {Hex.encode got}, want {expected}"
      (Hex.encode got == expected)
  return rows.length

private def notConnected : IO Unit := do
  match Tls.Client.start {
      clientRandom := fill 32 0x51
      x25519Private := fill 32 0x52 } with
  | .error error => throw (IO.userError s!"start: {error}")
  | .ok output =>
    check "exporter before the handshake completed"
      (match Tls.Client.exportKeyingMaterial output.state "label" 32 with
        | .error (.notConnected _) => true
        | _ => false)

def main : IO Unit := do
  let n ← opensslVectors "openssl-exporter.txt" .sha256
  let n384 ← opensslVectors "openssl-exporter-sha384.txt" .sha384
  notConnected
  IO.println s!"exporter: {n} SHA-256 and {n384} SHA-384 OpenSSL vectors passed"
