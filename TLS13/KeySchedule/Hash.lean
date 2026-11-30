module

public section

/-!
The hash of a TLS 1.3 cipher suite, as plain data so that both the declarative
specification (`TLS13.KeySchedule.Spec`) and the executable key schedule can
name it. The HACL\* operations for each hash are defined in
`TLS13.KeySchedule`.
-/

namespace TLS13
namespace KeySchedule

/-- The hash of a TLS 1.3 cipher suite. -/
inductive Hash where
  /-- `TLS_AES_128_GCM_SHA256`, `TLS_CHACHA20_POLY1305_SHA256`. -/
  | sha256
  /-- `TLS_AES_256_GCM_SHA384`. -/
  | sha384
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `Hash.length`, in bytes. -/
@[expose] def Hash.length : Hash → Nat
  | .sha256 => 32
  | .sha384 => 48

end KeySchedule
end TLS13
