module

public import HaclStar.Hkdf
public import HaclStar.Hmac
public import HaclStar.Sha256
public import TLS13.KeySchedule.Hash

public section

/-!
TLS 1.3 key schedule (RFC 8446 §7.1), for the SHA-256 and SHA-384 cipher suites.
Every function takes the suite's `Hash` explicitly.

The cryptographic core is HKDF-Extract/Expand (`HaclStar.Hkdf`); this module
adds the pure-Lean labelled-derivation layer on top: `HKDF-Expand-Label`,
`Derive-Secret`, and the extract steps that chain the Early / Handshake /
Master secrets. Everything here is a total function of its inputs — the state
machine that sequences these calls with real handshake transcripts lives above.
-/

namespace TLS13
namespace KeySchedule

open HaclStar

namespace Hash

/-- The hash function (HACL*). -/
def digest : Hash → ByteArray → ByteArray
  | .sha256 => HaclStar.sha256
  | .sha384 => HaclStar.sha384

/-- HKDF-Extract (HACL*). -/
def extract : Hash → ByteArray → ByteArray → ByteArray
  | .sha256 => Hkdf.extractSha256
  | .sha384 => Hkdf.extractSha384

/-- HKDF-Expand (HACL*). -/
def expand : Hash → ByteArray → ByteArray → UInt32 → ByteArray
  | .sha256 => Hkdf.expandSha256
  | .sha384 => Hkdf.expandSha384

/-- HMAC (HACL*), for the Finished MAC. -/
def hmac : Hash → ByteArray → ByteArray → ByteArray
  | .sha256 => HaclStar.hmacSha256
  | .sha384 => HaclStar.hmacSha384

end Hash

/-- Output length of SHA-256, in bytes. Also the size of an X25519 or P-256
ECDHE shared secret, which is what the engines check it against; secret sizes
are `Hash.length`. -/
def hashLen : Nat := 32

/-- The all-zero `Hash.length`-byte string — TLS 1.3's `0` for a secret-sized
value (the default salt and the no-PSK / no-(EC)DHE inputs). -/
def zeros (hash : Hash) : ByteArray :=
  ByteArray.mk ((List.replicate hash.length (0 : UInt8)).toArray)

private def u16be (n : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (n >>> 8), UInt8.ofNat n]

/-- The `HkdfLabel` structure serialized per RFC 8446 §7.1:
`length` (uint16), then `"tls13 " ++ label` and `context`, each with a one-byte
length prefix. `label` is expected to be ≤ 249 bytes and `context` ≤ 255. -/
def hkdfLabel (length : Nat) (label context : ByteArray) : ByteArray :=
  let full := "tls13 ".toUTF8 ++ label
  u16be length
    ++ ByteArray.mk #[UInt8.ofNat full.size] ++ full
    ++ ByteArray.mk #[UInt8.ofNat context.size] ++ context

/-- `HKDF-Expand-Label(secret, label, context, length)`. -/
def expandLabel (hash : Hash) (secret : ByteArray) (label : String) (context : ByteArray)
    (length : Nat) : ByteArray :=
  hash.expand secret (hkdfLabel length label.toUTF8 context) (UInt32.ofNat length)

/-- `Derive-Secret(secret, label, transcriptHash)` — `HKDF-Expand-Label` with the
transcript hash as context and the hash length as the output length. The caller
passes the already-computed transcript hash (the suite hash of the handshake
messages), so this stays independent of transcript bookkeeping. -/
def deriveSecret (hash : Hash) (secret : ByteArray) (label : String)
    (transcriptHash : ByteArray) : ByteArray :=
  expandLabel hash secret label transcriptHash hash.length

/-- Early Secret = `HKDF-Extract(0, PSK)`. With no pre-shared key, `psk` is the
all-zero string, giving RFC 8448's `33ad0a1c…`. -/
def earlySecret (hash : Hash) (psk : ByteArray := zeros hash) : ByteArray :=
  hash.extract (zeros hash) psk

/-- Handshake Secret = `HKDF-Extract(Derive-Secret(Early, "derived", ""), (EC)DHE)`.
`ecdheSecret` is the ECDHE shared secret; `emptyHash` is the suite hash of the
empty string (the transcript hash used by the "derived" step). -/
def handshakeSecret (hash : Hash) (early ecdheSecret emptyHash : ByteArray) : ByteArray :=
  hash.extract (deriveSecret hash early "derived" emptyHash) ecdheSecret

/-- Master Secret = `HKDF-Extract(Derive-Secret(Handshake, "derived", ""), 0)`. -/
def masterSecret (hash : Hash) (handshake emptyHash : ByteArray) : ByteArray :=
  hash.extract (deriveSecret hash handshake "derived" emptyHash) (zeros hash)

/-- RFC 8446 §7.5 `TLS-Exporter(label, context_value, key_length)`:
`HKDF-Expand-Label(Derive-Secret(Secret, label, ""), "exporter",
Hash(context_value), key_length)`, where `Secret` is the exporter master secret
(`"exp master"`). `emptyHash` is the suite hash of the empty string and
`contextHash` that of the context value. In TLS 1.3 an absent context is the same as an
empty one (RFC 8446 §7.5), which is what OpenSSL's
`SSL_export_keying_material(..., use_context = 0)` computes. -/
def exporter (hash : Hash) (exporterMasterSecret : ByteArray) (label : String)
    (emptyHash contextHash : ByteArray) (length : Nat) : ByteArray :=
  expandLabel hash (deriveSecret hash exporterMasterSecret label emptyHash) "exporter"
    contextHash length

end KeySchedule
end TLS13
