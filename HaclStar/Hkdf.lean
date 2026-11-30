module

public section

/-!
HKDF-SHA256 (RFC 5869), via HACL*'s `Hacl_HKDF_{extract,expand}_sha2_256`.
These two operations are the whole of the TLS 1.3 key schedule's cryptographic
core; the labelled derivations in RFC 8446 §7.1 are built on top in pure Lean.
-/

namespace HaclStar
namespace Hkdf

/-- HKDF-Extract: derive a 32-byte pseudorandom key from input keying material
`ikm` and a `salt`. An input too large for HACL's `uint32_t` length API returns
the empty `ByteArray` misuse sentinel. -/
@[extern "tls13_hacl_hkdf_extract_sha256"]
opaque extractSha256 (salt ikm : ByteArray) : ByteArray

/-- HKDF-Expand: stretch a pseudorandom key `prk` to `len` bytes bound to
`info`. A length above 255·32 = 8160 (RFC 5869), or an input too large for
HACL's `uint32_t` length API, returns the empty `ByteArray` misuse sentinel.
That is also the valid result for `len = 0`, so a caller that needs to
distinguish misuse must validate the requested length first. -/
@[extern "tls13_hacl_hkdf_expand_sha256"]
opaque expandSha256 (prk info : ByteArray) (len : UInt32) : ByteArray

/-- HKDF-Extract with SHA-384 (48-byte pseudorandom key), for
`TLS_AES_256_GCM_SHA384`; the same misuse sentinel as `extractSha256`. -/
@[extern "tls13_hacl_hkdf_extract_sha384"]
opaque extractSha384 (salt ikm : ByteArray) : ByteArray

/-- HKDF-Expand with SHA-384. A length above 255·48 = 12240, or an input too
large for HACL's `uint32_t` length API, returns the empty `ByteArray`. -/
@[extern "tls13_hacl_hkdf_expand_sha384"]
opaque expandSha384 (prk info : ByteArray) (len : UInt32) : ByteArray

end Hkdf
end HaclStar
