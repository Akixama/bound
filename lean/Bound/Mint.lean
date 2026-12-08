import Bound.Gate

namespace Bound

/-- This parser accepts the exact bytes of a Solana mint account, encoded as hex by the host.
    The account owner and the RPC response are still external trust boundaries. -/
structure DecodedMint where
  facts : MintFacts
  supply : Nat
  decimals : Nat
  extensionTypes : List Nat
  deriving Repr, DecidableEq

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

def byteAt (data : Array UInt8) (offset : Nat) : Nat :=
  (data[offset]?.getD 0).toNat

def readLE (data : Array UInt8) (start count : Nat) : Nat :=
  (List.range count).foldl (fun total index =>
    total + byteAt data (start + index) * 256 ^ index) 0

/-- A TLV record must fit fully inside the account. Unknown extensions remain unassessed. -/
def readExtensions (data : Array UInt8) (offset fuel : Nat) : Option (List Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if offset == data.size then some []
    else if offset + 4 > data.size then none
    else
      let kind := readLE data offset 2
      let length := readLE data (offset + 2) 2
      if kind == 0 && length == 0 then some []
      else if offset + 4 + length > data.size then none
      else do
        let rest ← readExtensions data (offset + 4 + length) fuel
        pure (kind :: rest)

def decodeMint (isToken2022 : Bool) (data : Array UInt8) : Option DecodedMint := do
  if data.size < 82 then none else
  let mintTag := readLE data 0 4
  let freezeTag := readLE data 46 4
  if !(mintTag == 0 || mintTag == 1) || !(freezeTag == 0 || freezeTag == 1) then none else
  if byteAt data 45 != 1 then none else
  let extensions : Option (List Nat) :=
    if !isToken2022 then if data.size == 82 then some [] else none
    else if data.size == 82 then some []
    else if data.size < 166 || byteAt data 165 != 1 then none
    else readExtensions data 166 (data.size + 1)
  let types := extensions.getD []
  pure {
    facts := {
      mintAuthorityActive := mintTag == 1
      freezeAuthorityActive := freezeTag == 1
      extensionsAssessed := extensions.isSome && types.all (fun kind => kind == 18 || kind == 19)
    }
    supply := readLE data 36 8
    decimals := byteAt data 44
    extensionTypes := types
  }

def decodeMintHex (isToken2022 : Bool) (source : String) : Option DecodedMint := do
  let data ← hexBytes source.toList
  decodeMint isToken2022 data

/-- A successful decode always has a valid mint account length. -/
theorem decodeMint_requires_layout (isToken2022 : Bool) (data : Array UInt8)
    (mint : DecodedMint) (h : decodeMint isToken2022 data = some mint) : 82 <= data.size := by
  by_cases hsize : data.size < 82
  · simp [decodeMint, hsize] at h
  · omega

end Bound
