module

public section

/-!
AES-128-GCM and AES-256-GCM (FIPS 197, NIST SP 800-38D) in pure Lean, for the TLS 1.3 cipher
suite `TLS_AES_128_GCM_SHA256`.

HACL\*'s portable C has no AES-GCM: the pinned distribution has it only as Vale
assembly for x86-64 AES-NI and POWER8, behind EverCrypt's CPU detection. This
module is the portable fallback. Unlike the HACL\* primitives it carries **no
proof of correctness and is not constant-time**: the S-box is a table indexed
by secret bytes, and the GHASH multiply branches on secret bits. It is checked
against NIST, RFC 8448 and OpenSSL vectors in `Test/AesGcmTest.lean`.

The AES block cipher is adapted from `LeanS7CommPlus/Aes.lean` in
[lean-s7commplus](https://github.com/gijzelaerr/lean-s7commplus) (MIT,
by the same author as this adaptation).

The interface mirrors `HaclStar.ChaCha20Poly1305`: a 16-byte key, a 12-byte
nonce, `encrypt` returning `ciphertext ‖ tag` and `decrypt` taking that layout.
-/

namespace TLS13
namespace AesGcm

/-- AES-128-GCM key length. -/
@[expose] def keyLength : Nat := 16
/-- AES-256-GCM key length. -/
@[expose] def keyLength256 : Nat := 32

/-- AES-128 and AES-256 keys. -/
def validKey (key : ByteArray) : Bool :=
  key.size == keyLength || key.size == keyLength256
@[expose] def nonceLength : Nat := 12
@[expose] def tagLength : Nat := 16

/-! ## AES-128 -/

/-- The FIPS 197 S-box. -/
def sbox : Array UInt8 := #[
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

@[inline] private def sub (byte : UInt8) : UInt8 := sbox[byte.toNat]!

/-- Multiplication by x in GF(2⁸). -/
@[inline] private def xtime (byte : UInt8) : UInt8 :=
  if byte &&& 0x80 = 0 then byte <<< 1 else (byte <<< 1) ^^^ 0x1b

/-- The 176 bytes of the 11 round keys of a 16-byte key (FIPS 197 §5.2). -/
def expandKey (key : ByteArray) : ByteArray := Id.run do
  -- Nk words of key, Nr = Nk + 6 rounds, 4 (Nr + 1) words of round keys.
  let nk := if key.size == 32 then 8 else 4
  let mut w := key.extract 0 (4 * nk)
  let mut rcon : UInt8 := 1
  for i in [nk:4 * (nk + 7)] do
    let t0 := w.get! (4 * (i - 1))
    let t1 := w.get! (4 * (i - 1) + 1)
    let t2 := w.get! (4 * (i - 1) + 2)
    let t3 := w.get! (4 * (i - 1) + 3)
    let (t0, t1, t2, t3) :=
      if i % nk = 0 then (sub t1 ^^^ rcon, sub t2, sub t3, sub t0)
      else if nk == 8 && i % nk = 4 then (sub t0, sub t1, sub t2, sub t3)
      else (t0, t1, t2, t3)
    if i % nk = 0 then rcon := xtime rcon
    w := w.push (w.get! (4 * (i - nk)) ^^^ t0)
    w := w.push (w.get! (4 * (i - nk) + 1) ^^^ t1)
    w := w.push (w.get! (4 * (i - nk) + 2) ^^^ t2)
    w := w.push (w.get! (4 * (i - nk) + 3) ^^^ t3)
  return w

private def addRoundKey (state : Array UInt8) (keys : ByteArray) (round : Nat) :
    Array UInt8 :=
  Array.ofFn (n := 16) fun i => state[i.val]! ^^^ keys.get! (16 * round + i.val)

/-- SubBytes and ShiftRows: byte `r + 4c` of the result is S(byte `r + 4(c + r)`). -/
private def subShift (state : Array UInt8) : Array UInt8 :=
  Array.ofFn (n := 16) fun i =>
    let row := i.val % 4
    let column := i.val / 4
    sub state[row + 4 * ((column + row) % 4)]!

private def mixColumns (state : Array UInt8) : Array UInt8 :=
  Array.ofFn (n := 16) fun i =>
    let row := i.val % 4
    let base := 4 * (i.val / 4)
    let a (k : Nat) := state[base + (row + k) % 4]!
    xtime (a 0) ^^^ (xtime (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3

/-- Encrypt one 16-byte block under expanded round keys. -/
def encryptBlockExpanded (keys : ByteArray) (block : ByteArray) : ByteArray := Id.run do
  -- 11 round keys for AES-128, 15 for AES-256.
  let rounds := keys.size / 16 - 1
  let mut state := addRoundKey (Array.ofFn (n := 16) fun i => block.get! i.val) keys 0
  for round in [1:rounds] do
    state := addRoundKey (mixColumns (subShift state)) keys round
  state := addRoundKey (subShift state) keys rounds
  return ByteArray.mk state

/-- Encrypt one 16-byte block under a 16- or 32-byte key (FIPS 197). -/
def encryptBlock (key block : ByteArray) : ByteArray :=
  encryptBlockExpanded (expandKey key) block

/-! ## GHASH (SP 800-38D §6.4) -/

/-- A GF(2¹²⁸) element as its first and last eight bytes, big-endian. -/
structure Block where
  hi : UInt64
  lo : UInt64
  deriving BEq, Inhabited

private def readUInt64 (bytes : ByteArray) (offset : Nat) : UInt64 := Id.run do
  let mut value : UInt64 := 0
  for i in [0:8] do
    value := (value <<< 8) ||| (bytes.get! (offset + i)).toUInt64
  return value

/-- The 16 bytes at `offset`, zero-padded past the end of `bytes`. -/
def Block.read (bytes : ByteArray) (offset : Nat) : Block :=
  if offset + 16 ≤ bytes.size then
    ⟨readUInt64 bytes offset, readUInt64 bytes (offset + 8)⟩
  else
    let tail := bytes.extract offset bytes.size
    let padded := tail ++ ByteArray.mk (Array.replicate (16 - tail.size) 0)
    ⟨readUInt64 padded 0, readUInt64 padded 8⟩

private def pushUInt64 (out : ByteArray) (value : UInt64) : ByteArray := Id.run do
  let mut out := out
  for i in [0:8] do
    out := out.push (value >>> (56 - 8 * i).toUInt64).toUInt8
  return out

def Block.toBytes (block : Block) : ByteArray :=
  pushUInt64 (pushUInt64 (ByteArray.emptyWithCapacity 16) block.hi) block.lo

instance : XorOp Block := ⟨fun a b => ⟨a.hi ^^^ b.hi, a.lo ^^^ b.lo⟩⟩

/-- `x • y` in GF(2¹²⁸) with GCM's bit order (SP 800-38D Algorithm 1). -/
def Block.mul (x y : Block) : Block := Id.run do
  let mut z : Block := ⟨0, 0⟩
  let mut v := y
  for i in [0:128] do
    let bit := if i < 64 then (x.hi >>> (63 - i).toUInt64) &&& 1
      else (x.lo >>> (127 - i).toUInt64) &&& 1
    if bit == 1 then z := z ^^^ v
    let carry := v.lo &&& 1
    v := ⟨v.hi >>> 1, (v.lo >>> 1) ||| (v.hi <<< 63)⟩
    if carry == 1 then v := ⟨v.hi ^^^ 0xe100000000000000, v.lo⟩
  return z

/-- Fold the blocks of `bytes`, zero-padded to a multiple of 16, into the
GHASH accumulator. -/
private def ghashUpdate (h : Block) (acc : Block) (bytes : ByteArray) : Block := Id.run do
  let mut acc := acc
  for i in [0:(bytes.size + 15) / 16] do
    acc := (acc ^^^ Block.read bytes (16 * i)).mul h
  return acc

/-- `GHASH_H(A ‖ 0ᵛ ‖ C ‖ 0ᵘ ‖ [len(A)]₆₄ ‖ [len(C)]₆₄)`. -/
def ghash (h : Block) (aad ciphertext : ByteArray) : Block :=
  let acc := ghashUpdate h (ghashUpdate h ⟨0, 0⟩ aad) ciphertext
  (acc ^^^ (⟨(8 * aad.size).toUInt64, (8 * ciphertext.size).toUInt64⟩ : Block)).mul h

/-! ## GCM with a 96-bit IV -/

/-- Counter block `IV ‖ [counter]₃₂`. -/
private def counterBlock (nonce : ByteArray) (counter : UInt32) : ByteArray :=
  (((nonce.push (counter >>> 24).toUInt8).push (counter >>> 16).toUInt8).push
    (counter >>> 8).toUInt8).push counter.toUInt8

/-- GCTR starting at counter 2 (`inc32(J₀)` for a 96-bit IV). -/
private def gctr (keys nonce input : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity input.size
  for i in [0:(input.size + 15) / 16] do
    let stream := encryptBlockExpanded keys (counterBlock nonce (2 + i.toUInt32))
    for j in [16 * i:min (16 * i + 16) input.size] do
      out := out.push (input.get! j ^^^ stream.get! (j - 16 * i))
  return out

private def tag (keys nonce aad ciphertext : ByteArray) : ByteArray :=
  let h := Block.read (encryptBlockExpanded keys (ByteArray.mk (Array.replicate 16 0))) 0
  let s := ghash h aad ciphertext
  (s ^^^ Block.read (encryptBlockExpanded keys (counterBlock nonce 1)) 0).toBytes

/-- Inputs past SP 800-38D's limits (2³⁹ − 256 bits of plaintext, 2⁶⁴ − 1 bits
of additional data) are refused. TLS records are far below both. -/
private def withinLimits (aad text : ByteArray) : Bool :=
  text.size ≤ (2 ^ 39 - 256) / 8 && aad.size < 2 ^ 61

/-- AEAD-Encrypt. Returns `ciphertext ‖ tag` (`plaintext.size + 16` bytes). A
key that is not 16 or 32 bytes, a nonce not exactly 12 bytes, or an input past the
GCM limits returns the empty `ByteArray` misuse sentinel, as
`HaclStar.ChaCha20Poly1305.encrypt` does. -/
def encrypt (key nonce aad plaintext : ByteArray) : ByteArray :=
  if !validKey key || nonce.size != nonceLength || !withinLimits aad plaintext then
    ByteArray.empty
  else
    let keys := expandKey key
    let ciphertext := gctr keys nonce plaintext
    ciphertext ++ tag keys nonce aad ciphertext

/-- Compare two byte strings without exiting at the first difference. -/
private def bytesEqual (a b : ByteArray) : Bool :=
  a.size == b.size &&
    (List.range a.size).foldl (fun acc i => acc ||| (a.get! i ^^^ b.get! i)) 0 == 0

/-- AEAD-Decrypt of `ciphertext ‖ tag`. Returns `none` on tag mismatch, invalid
key or nonce length, an input past the GCM limits, or an input shorter than
the 16-byte tag. -/
def decrypt (key nonce aad ctAndTag : ByteArray) : Option ByteArray :=
  if !validKey key || nonce.size != nonceLength || ctAndTag.size < tagLength then
    none
  else
    let ciphertext := ctAndTag.extract 0 (ctAndTag.size - tagLength)
    if !withinLimits aad ciphertext then
      none
    else
      let keys := expandKey key
      if bytesEqual (tag keys nonce aad ciphertext)
          (ctAndTag.extract (ctAndTag.size - tagLength) ctAndTag.size) then
        some (gctr keys nonce ciphertext)
      else
        none

end AesGcm
end TLS13
