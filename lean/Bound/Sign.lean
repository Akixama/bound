import Bound.Crypto

/-!
# Signing: SHA-512 and Ed25519

Enough to sign Solana transactions in Lean: SHA-512 (FIPS 180-4), and Ed25519 key derivation and
signing (RFC 8032). SHA-512's constants are not typed in: Lean works them out from the primes, as
the standard defines them. The test vectors below are checked on every build.

This is for LeanPad's devnet deployer. It is not constant time, so it is no place for a key with value.
-/

namespace Bound

/-! ## SHA-512 -/

/-- `⌊n^(1/k)⌋`, by bisection. -/
def iroot (n k : Nat) : Nat :=
  let rec go (lo hi : Nat) : Nat → Nat
    | 0 => lo
    | fuel + 1 => if hi ≤ lo + 1 then lo else
      let mid := (lo + hi) / 2
      if mid ^ k ≤ n then go mid hi fuel else go lo mid fuel
  go 0 (n + 1) 400

def primes (n : Nat) : List Nat :=
  ((List.range 500).filter fun m => 2 ≤ m ∧ (List.range m).all fun d => d < 2 ∨ m % d != 0).take n

/-- The first 64 bits of the fractional parts of the cube roots of the first 80 primes. -/
def sha512K : Array UInt64 := ((primes 80).map fun q => (iroot (q * 2 ^ 192) 3 % 2 ^ 64).toUInt64).toArray

/-- The first 64 bits of the fractional parts of the square roots of the first 8 primes. -/
def sha512H0 : Array UInt64 := ((primes 8).map fun q => (iroot (q * 2 ^ 128) 2 % 2 ^ 64).toUInt64).toArray

#guard sha512K[0]! == 0x428a2f98d728ae22 && sha512K[79]! == 0x6c44198c4a475817
#guard sha512H0[0]! == 0x6a09e667f3bcc908 && sha512H0[7]! == 0x5be0cd19137e2179

@[inline] def rotr64 (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

def sha512Block (h : Array UInt64) (data : Array UInt8) (start : Nat) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := Array.replicate 80 0
  for i in [0:16] do
    let mut x : UInt64 := 0
    for k in [0:8] do x := (x <<< 8) ||| (data[start + 8 * i + k]?.getD 0).toUInt64
    w := w.set! i x
  for i in [16:80] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)
    let s1 := rotr64 y 19 ^^^ rotr64 y 61 ^^^ (y >>> 6)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
  for i in [0:80] do
    let t1 := hh + (rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41) + ((e &&& f) ^^^ (~~~e &&& g)) + sha512K[i]! + w[i]!
    let t2 := (rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def sha512 (msg : Array UInt8) : Array UInt8 :=
  let withOne := msg.push 0x80
  let padded := withOne ++ Array.replicate ((128 + 112 - withOne.size % 128) % 128) 0 ++ natToBytesBE (msg.size * 8) 16
  let h := (List.range (padded.size / 128)).foldl (fun h i => sha512Block h padded (128 * i)) sha512H0
  h.foldl (fun out word => out ++ natToBytesBE word.toNat 8) #[]

#guard toHex (sha512 "abc".toUTF8.data) ==
  "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
#guard toHex (sha512 "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8.data) ==
  "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"

/-! ## Ed25519 -/

/-- The order of the base point. -/
def ed25519Order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- A point in extended coordinates: x = X/Z, y = Y/Z, xy = T/Z. -/
structure EdPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

def edBase : EdPoint :=
  let x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  let y := 46316835694926478169428394003475163141307993866256225615783033603165251855960
  ⟨x, y, 1, x * y % p25519⟩

def edZero : EdPoint := ⟨0, 1, 1, 0⟩

/-- Addition on `-x² + y² = 1 + d x² y²`, which also doubles. -/
def edAdd (P Q : EdPoint) : EdPoint :=
  let p := p25519
  let a := (P.y + p - P.x) * (Q.y + p - Q.x) % p
  let b := (P.y + P.x) * (Q.y + Q.x) % p
  let c := P.t * 2 * d25519 % p * Q.t % p
  let d := P.z * 2 * Q.z % p
  let e := (b + p - a) % p
  let f := (d + p - c) % p
  let g := (d + c) % p
  let h := (b + a) % p
  ⟨e * f % p, g * h % p, f * g % p, e * h % p⟩

/-- `n · P`, by double and add from the top bit. -/
def edMul (n : Nat) (P : EdPoint) : EdPoint :=
  (List.range 256).foldr (fun i acc => let d := edAdd acc acc; if n / 2 ^ i % 2 == 1 then edAdd d P else d) edZero

/-- The 32-byte encoding: y little-endian, with x's low bit in the top bit. -/
def edEncode (P : EdPoint) : Array UInt8 :=
  let zi := powMod P.z (p25519 - 2) p25519
  let x := P.x * zi % p25519
  let y := P.y * zi % p25519
  natToBytesBE (y + (x % 2) * 2 ^ 255) 32 |>.reverse

/-- The secret scalar and the nonce prefix a 32-byte seed expands to. -/
def edExpand (seed : Array UInt8) : Nat × Array UInt8 :=
  let h := sha512 seed
  let a := readLE h 0 32
  ((a - a % 8) % 2 ^ 254 + 2 ^ 254, h.extract 32 64)

/-- The public key of a 32-byte seed. -/
def edPublic (seed : Array UInt8) : Array UInt8 := edEncode (edMul (edExpand seed).1 edBase)

/-- An Ed25519 signature of `msg` with the key whose seed is `seed`. -/
def edSign (seed msg : Array UInt8) : Array UInt8 :=
  let (a, prefix_) := edExpand seed
  let pub := edEncode (edMul a edBase)
  let r := readLE (sha512 (prefix_ ++ msg)) 0 64 % ed25519Order
  let R := edEncode (edMul r edBase)
  let k := readLE (sha512 (R ++ pub ++ msg)) 0 64 % ed25519Order
  R ++ (natToBytesBE ((r + k * a) % ed25519Order) 32).reverse

-- RFC 8032, section 7.1, tests 1 and 2
#guard toHex (edPublic ((ofHex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60").getD #[])) ==
  "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
#guard toHex (edSign ((ofHex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60").getD #[]) #[]) ==
  "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
#guard toHex (edSign ((ofHex "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb").getD #[]) #[0x72]) ==
  "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"

end Bound
