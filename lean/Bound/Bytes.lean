namespace Bound

/-! Byte helpers shared by every decoder: hex input from the host, little-endian integers,
    Solana's compact-u16 length prefix, and base58 for public keys. -/

def hexNibble (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 <= n && n <= 57 then some (n - 48)
  else if 65 <= n && n <= 70 then some (n - 65 + 10)
  else if 97 <= n && n <= 102 then some (n - 97 + 10)
  else none

def hexBytes : List Char → Option (Array UInt8)
  | [] => some #[]
  | hi :: lo :: rest => do
    let a ← hexNibble hi
    let b ← hexNibble lo
    let tail ← hexBytes rest
    pure (#[UInt8.ofNat (16 * a + b)] ++ tail)
  | _ => none

def ofHex (s : String) : Option (Array UInt8) := hexBytes s.toList

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def toHex (data : Array UInt8) : String :=
  data.foldl (fun s b => s.push (hexDigit (b.toNat / 16)) |>.push (hexDigit (b.toNat % 16))) ""

def byteAt (data : Array UInt8) (offset : Nat) : Nat :=
  (data[offset]?.getD 0).toNat

/-- Little-endian unsigned integer of `count` bytes starting at `start`. -/
def readLE (data : Array UInt8) (start : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => byteAt data start + 256 * readLE data (start + 1) count

theorem byteAt_lt (data : Array UInt8) (k : Nat) : byteAt data k < 256 := by
  unfold byteAt; exact (data[k]?.getD 0).toNat_lt

/-- `readLE` never exceeds what `count` bytes can hold. -/
theorem readLE_lt (data : Array UInt8) (start count : Nat) :
    readLE data start count < 256 ^ count := by
  induction count generalizing start with
  | zero => simp [readLE]
  | succ n ih =>
    simp only [readLE, Nat.pow_succ]
    have := ih (start + 1)
    have := byteAt_lt data start
    omega

/-- Solana's compact-u16: 7 bits per byte, at most three bytes. Returns the value and its width. -/
def readCompactU16 (data : Array UInt8) (offset : Nat) : Option (Nat × Nat) :=
  if offset >= data.size then none
  else if byteAt data offset < 128 then some (byteAt data offset, 1)
  else if offset + 1 >= data.size then none
  else if byteAt data (offset + 1) < 128 then
    if byteAt data (offset + 1) = 0 then none
    else some (byteAt data offset % 128 + byteAt data (offset + 1) * 128, 2)
  else if offset + 2 >= data.size then none
  else if byteAt data (offset + 2) = 0 ∨ byteAt data (offset + 2) > 3 then none
  else some (byteAt data offset % 128 + (byteAt data (offset + 1) % 128) * 128
    + byteAt data (offset + 2) * 16384, 3)

/-- A compact-u16 always encodes a value that fits in 16 bits and uses one to three bytes. -/
theorem readCompactU16_bounds (data : Array UInt8) (offset value width : Nat)
    (h : readCompactU16 data offset = some (value, width)) :
    value < 65536 ∧ 1 ≤ width ∧ width ≤ 3 := by
  have h0 := byteAt_lt data offset
  have h1 := byteAt_lt data (offset + 1)
  unfold readCompactU16 at h
  repeat' split at h
  all_goals simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals omega

/-- A 32-byte public key. -/
abbrev Pubkey := Array UInt8

def slice (data : Array UInt8) (start count : Nat) : Array UInt8 :=
  data.extract start (start + count)

def base58Alphabet : String := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

def base58Digit (c : Char) : Option Nat :=
  (base58Alphabet.toList.idxOf? c)

/-- Big-endian bytes of `n`, exactly `width` long (most significant first). -/
def natToBytesBE (n width : Nat) : Array UInt8 :=
  ((List.range width).reverse.map (fun i => UInt8.ofNat (n / 256 ^ i % 256))).toArray

/-- Decode base58 into exactly 32 bytes, as Solana addresses are. Leading '1's are zero bytes. -/
def base58Decode32 (s : String) : Option Pubkey := do
  let digits ← s.toList.mapM base58Digit
  if digits.isEmpty || digits.length > 44 then none else
  let n := digits.foldl (fun acc d => acc * 58 + d) 0
  if n >= 256 ^ 32 then none else
  let zeros := (digits.takeWhile (· == 0)).length
  let bytes := natToBytesBE n 32
  -- the count of leading zero bytes must agree with the count of leading '1's
  let leading := (bytes.toList.takeWhile (· == 0)).length
  if n == 0 then (if zeros == 32 then some bytes else none)
  else if leading != zeros then none else some bytes

def base58Encode (bytes : Array UInt8) : String :=
  let zeros := (bytes.toList.takeWhile (· == 0)).length
  let n := bytes.foldl (fun acc b => acc * 256 + b.toNat) 0
  let rec go (n fuel : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if n == 0 then acc else go (n / 58) fuel ((base58Alphabet.toList.getD (n % 58) '1') :: acc)
  String.ofList (List.replicate zeros '1' ++ go n (bytes.size * 2) [])

end Bound
