import Bound.Bytes

/-!
# The cryptography LeanPad needs to find accounts itself

Solana derives a program's accounts from seeds: SHA-256 of the seeds, the program and a marker,
kept only if the hash is *not* a point on the ed25519 curve. LeanPad computes these addresses here
instead of asking a library, so a pump.fun curve is found from its mint by Lean alone.

Also base64, the encoding Solana RPC and Jupiter use for account data and transactions.
-/

namespace Bound

/-! ## Base64 -/

def base64Alphabet : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

def base64Digit (c : Char) : Option Nat := base64Alphabet.toList.idxOf? c

/-- Decode standard base64. Padding is optional; any other character fails. -/
def base64Decode (s : String) : Option (Array UInt8) := do
  let digits ← (s.toList.filter (· != '=')).mapM base64Digit
  let rec go : List Nat → Array UInt8 → Option (Array UInt8)
    | a :: b :: c :: d :: rest, out =>
      let n := ((a * 64 + b) * 64 + c) * 64 + d
      go rest ((out.push (UInt8.ofNat (n / 65536))).push (UInt8.ofNat (n / 256 % 256)) |>.push (UInt8.ofNat (n % 256)))
    | [a, b, c], out =>
      let n := ((a * 64 + b) * 64 + c) * 64
      some ((out.push (UInt8.ofNat (n / 65536))).push (UInt8.ofNat (n / 256 % 256)))
    | [a, b], out => some (out.push (UInt8.ofNat ((a * 64 + b) * 4096 / 65536)))
    | [], out => some out
    | [_], _ => none
  go digits #[]

def base64Encode (data : Array UInt8) : String :=
  let digit (n : Nat) : Char := base64Alphabet.toList.getD (n % 64) 'A'
  let rec go : List UInt8 → List Char → List Char
    | a :: b :: c :: rest, acc =>
      let n := (a.toNat * 256 + b.toNat) * 256 + c.toNat
      go rest (acc ++ [digit (n / 262144), digit (n / 4096), digit (n / 64), digit n])
    | [a, b], acc =>
      let n := (a.toNat * 256 + b.toNat) * 256
      acc ++ [digit (n / 262144), digit (n / 4096), digit (n / 64), '=']
    | [a], acc =>
      let n := a.toNat * 65536
      acc ++ [digit (n / 262144), digit (n / 4096), '=', '=']
    | [], acc => acc
  String.ofList (go data.toList [])

#guard base64Decode "aGVsbG8=" == some "hello".toUTF8.data
#guard base64Encode "hello!".toUTF8.data == "aGVsbG8h"
#guard (base64Decode (base64Encode #[1, 2, 3, 250, 251])) == some #[1, 2, 3, 250, 251]

/-! ## SHA-256 (FIPS 180-4) -/

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def sha256H0 : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message padded to whole 64-byte blocks, with its bit length at the end. -/
def sha256Pad (msg : Array UInt8) : Array UInt8 :=
  let withOne := msg.push 0x80
  let zeros := (64 + 56 - withOne.size % 64) % 64
  withOne ++ Array.replicate zeros 0 ++ natToBytesBE (msg.size * 8) 8

def sha256Block (h : Array UInt32) (data : Array UInt8) (start : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [0:16] do
    let b (k : Nat) : UInt32 := (data[start + 4 * i + k]?.getD 0).toUInt32
    w := w.set! i ((b 0 <<< 24) ||| (b 1 <<< 16) ||| (b 2 <<< 8) ||| b 3)
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
  for i in [0:64] do
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) + sha256K[i]! + w[i]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def sha256 (msg : Array UInt8) : Array UInt8 :=
  let padded := sha256Pad msg
  let h := (List.range (padded.size / 64)).foldl (fun h i => sha256Block h padded (64 * i)) sha256H0
  h.foldl (fun out word => out ++ natToBytesBE word.toNat 4) #[]

#guard toHex (sha256 "abc".toUTF8.data) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard toHex (sha256 #[]) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-! ## Ed25519: is a 32-byte string a curve point? -/

/-- The field prime 2^255 - 19. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- The curve constant d = -121665 / 121666 mod p. -/
def d25519 : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- `b ^ e mod m` by repeated squaring. -/
def powMod (b e m : Nat) : Nat :=
  if h : e = 0 then 1 % m else
    let half := powMod (b * b % m) (e / 2) m
    if e % 2 = 0 then half else half * b % m
termination_by e
decreasing_by omega

/-- The bytes decompress to a point of the curve, as curve25519-dalek decides it:
    y is read little-endian with the sign bit cleared, and x² = (y² - 1) / (d·y² + 1) must be a square. -/
def isOnCurve (bytes : Array UInt8) : Bool :=
  let y := readLE bytes 0 32 % 2 ^ 255 % p25519
  let u := (y * y + p25519 - 1) % p25519
  let v := (d25519 * y % p25519 * y + 1) % p25519
  let x2 := u * powMod v (p25519 - 2) p25519 % p25519
  x2 == 0 || powMod x2 ((p25519 - 1) / 2) p25519 == 1

/-! ## Program-derived addresses -/

def pdaMarker : Array UInt8 := "ProgramDerivedAddress".toUTF8.data

/-- `create_program_address`: the hash of seeds, program and marker, if it is off the curve. -/
def createProgramAddress (seeds : List (Array UInt8)) (program : Pubkey) : Option Pubkey :=
  offCurve (sha256 (seeds.foldl (· ++ ·) #[] ++ program ++ pdaMarker))
where
  offCurve (hash : Array UInt8) : Option Pubkey := if isOnCurve hash then none else some hash

/-- The address for one bump seed. -/
def withBump (seeds : List (Array UInt8)) (program : Pubkey) (n : Nat) : Option (Pubkey × Nat) :=
  (createProgramAddress (seeds ++ [#[UInt8.ofNat n]]) program).map (·, n)

/-- `find_program_address`: the first bump from 255 down whose address is off the curve. -/
def findProgramAddress (seeds : List (Array UInt8)) (program : Pubkey) : Option (Pubkey × Nat) :=
  (List.range 256).reverse.findSome? (withBump seeds program)

theorem offCurve_off_curve (hash key : Array UInt8)
    (h : createProgramAddress.offCurve hash = some key) : isOnCurve key = false := by
  unfold createProgramAddress.offCurve at h
  cases hc : isOnCurve hash
  · rw [hc] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [← h]; exact hc
  · rw [hc] at h
    simp only [↓reduceIte, reduceCtorEq] at h

/-- A derived address is never a curve point, so no private key can sign for it. -/
theorem createProgramAddress_off_curve (seeds : List (Array UInt8)) (program key : Pubkey)
    (h : createProgramAddress seeds program = some key) : isOnCurve key = false :=
  offCurve_off_curve _ key h

theorem findProgramAddress_off_curve (seeds : List (Array UInt8)) (program key : Pubkey) (bump : Nat)
    (h : findProgramAddress seeds program = some (key, bump)) : isOnCurve key = false := by
  obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some h
  unfold withBump at hn
  cases hk : createProgramAddress (seeds ++ [#[UInt8.ofNat n]]) program with
  | none => rw [hk] at hn; cases hn
  | some k =>
    rw [hk] at hn
    injection hn with hn
    injection hn with hn
    rw [← hn]
    exact createProgramAddress_off_curve _ _ _ hk

def pumpProgram : String := "6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P"

/-- The pump.fun bonding curve of a mint: seeds `"bonding-curve"` and the mint. -/
def pumpCurveAddress (mint : Pubkey) : Option Pubkey := do
  let program ← base58Decode32 pumpProgram
  let (key, _) ← findProgramAddress ["bonding-curve".toUTF8.data, mint] program
  pure key

#guard (base58Decode32 "D87VQjKfM8yAJMf3FiFHwimWeUZsLgt5W3W7aQwjpump" >>= pumpCurveAddress).map base58Encode ==
  some "xY8gDfJfZTT45qWJZfn1U9pLmXYjPbBevVwFsBTVcY3"
#guard (base58Decode32 "C33RYruCfn965pVkDE7BsVMvHGpsooCgobsq9hsvpump" >>= pumpCurveAddress).map base58Encode ==
  some "7camvYanZoJmMSYaRjbwVCNcmwqwxMgbf1GynHiCkZ4r"
#guard (base58Decode32 pumpProgram).map isOnCurve == some true

end Bound
