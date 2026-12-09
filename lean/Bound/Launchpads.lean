import Bound.Curve
import Bound.Crypto

/-!
# The launchpad aggregator

A token still on a launchpad has no pool, so market data shows no liquidity. LeanPad reads the
curve account of each launchpad itself, in Lean, and turns it into one `CurveReading`: how much
SOL the curve holds, how far it is to graduation, how many tokens it can still sell, and how to
bound what a buy returns. The same rules then apply to every launchpad.

Layouts come from each program's published source and were checked against live mainnet accounts:
- pump.fun `BondingCurve`, found from the mint by its program-derived address (`Bound.Crypto`).
- Raydium LaunchLab `PoolState` (429 bytes, Borsh) and `GlobalConfig` for the curve type.
- Meteora Dynamic Bonding Curve `VirtualPool` (416 bytes after the discriminator, zero-copy) and
  `PoolConfig` for the migration threshold.
-/

namespace Bound

inductive Launchpad where
  | pumpFun
  | launchLab
  | meteoraDbc
  deriving Repr, DecidableEq, BEq, Inhabited

def Launchpad.name : Launchpad → String
  | .pumpFun => "pump.fun"
  | .launchLab => "Raydium LaunchLab"
  | .meteoraDbc => "Meteora DBC"

def Launchpad.program : Launchpad → String
  | .pumpFun => "6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P"
  | .launchLab => "LanMV9sAd7wArD4vJFi2qDdfnVhFxYSUg6eADduJ3uj"
  | .meteoraDbc => "dbcij3LWUppWqq96dh6gJWwBifmcGfLSB5D4DuSMaqN"

/-- The launchpad DEX Screener reports for a pair, if LeanPad reads it. -/
def Launchpad.ofDex (dexId : String) : Option Launchpad :=
  match dexId with
  | "pumpfun" => some .pumpFun
  | "launchlab" | "raydium-launchlab" => some .launchLab
  | "meteoradbc" | "meteora-dbc" => some .meteoraDbc
  | _ => none

def Launchpad.all : List Launchpad := [.pumpFun, .launchLab, .meteoraDbc]

/-- An Anchor account starts with the first 8 bytes of sha256("account:" ++ name). -/
def anchorDiscriminator (name : String) : Array UInt8 := (sha256 ("account:" ++ name).toUTF8.data).extract 0 8

#guard anchorDiscriminator "PoolState" == #[247, 237, 227, 245, 215, 195, 222, 70]
#guard anchorDiscriminator "GlobalConfig" == #[149, 8, 156, 202, 160, 252, 176, 217]
#guard anchorDiscriminator "BondingCurve" == (pumpCurveDiscriminator.map UInt8.ofNat).toArray

def startsWith (data prefix_ : Array UInt8) : Bool := data.extract 0 prefix_.size == prefix_

def wrappedSol : String := "So11111111111111111111111111111111111111112"

/-- How Lean bounds the tokens a buy returns. -/
inductive Pricing where
  /-- A constant-product curve with these reserves: the exact output before fees. -/
  | constantProduct (quoteReserve baseReserve : Nat)
  /-- Only the spot price `num / den` quote units per base unit is known. A buy never lowers it,
      so `spend * den / num` bounds the output. -/
  | spot (num den : Nat)
  /-- A curve Lean cannot price: every buy on it is refused. -/
  | unknown
  deriving Repr, DecidableEq

/-- One launchpad curve, as Lean read it from the chain. -/
structure CurveReading where
  pad : Launchpad
  /-- The base mint the account says it trades, when the layout records it. -/
  baseMint : Option Pubkey
  quoteIsSol : Bool
  graduated : Bool
  /-- Lamports of real SOL on the curve. -/
  raised : Nat
  /-- How far to graduation, in basis points. -/
  progressBps : Nat
  /-- Tokens the curve can still sell. -/
  tokensLeft : Nat
  pricing : Pricing
  deriving Repr

def Pricing.bound (p : Pricing) (spend : Nat) : Nat :=
  match p with
  | .constantProduct q b => spend * b / (q + spend)
  | .spot num den => if num = 0 then 0 else spend * den / num
  | .unknown => 0

/-- The most tokens a buy of `spend` lamports can return from this curve, before fees. -/
def CurveReading.maxOut (r : CurveReading) (spend : Nat) : Nat := min (r.pricing.bound spend) r.tokensLeft

def boundedBps (part whole : Nat) : Nat := if whole = 0 then 10000 else min 10000 (part * 10000 / whole)

/-! ## Decoders -/

def readingOfPump (c : PumpCurve) : CurveReading :=
  { pad := .pumpFun, baseMint := none, quoteIsSol := true, graduated := c.complete,
    raised := c.realSol, progressBps := min 10000 (curveProgressBps c), tokensLeft := c.realTokens,
    pricing := .constantProduct c.virtualSol c.virtualTokens }

/-- LaunchLab's curve type, from its `GlobalConfig`: 0 constant product, 1 fixed price, 2 linear. -/
def decodeLaunchLabCurveType (data : Array UInt8) : Option Nat :=
  if data.size < 17 || !startsWith data (anchorDiscriminator "GlobalConfig") then none
  else some (byteAt data 16)

/-- The `GlobalConfig` a LaunchLab pool belongs to. -/
def launchLabConfigOf (pool : Array UInt8) : Option Pubkey :=
  if pool.size < 429 then none else some (slice pool 141 32)

def decodeLaunchLab (pool : Array UInt8) (curveType : Nat) : Option CurveReading :=
  if pool.size < 429 || !startsWith pool (anchorDiscriminator "PoolState") then none else
  let status := byteAt pool 17
  let totalSell := readLE pool 29 8
  let vBase := readLE pool 37 8
  let vQuote := readLE pool 45 8
  let rBase := readLE pool 53 8
  let rQuote := readLE pool 61 8
  let fundraise := readLE pool 69 8
  if rBase > vBase || rBase > totalSell then none else
  some {
    pad := .launchLab, baseMint := some (slice pool 205 32),
    quoteIsSol := base58Decode32 wrappedSol == some (slice pool 237 32),
    graduated := status != 0, raised := rQuote, progressBps := boundedBps rQuote fundraise,
    tokensLeft := totalSell - rBase,
    pricing := match curveType with
      | 0 => .constantProduct (vQuote + rQuote) (vBase - rBase)
      | 1 => .spot vQuote vBase
      | _ => .unknown }

/-- The `PoolConfig` a Meteora DBC pool belongs to. -/
def dbcConfigOf (pool : Array UInt8) : Option Pubkey :=
  if pool.size < 424 then none else some (slice pool 72 32)

/-- A DBC pool and its config. The pool's spot price is `sqrt_price² / 2^128` (Q64.64). -/
def decodeDbc (pool config : Array UInt8) : Option CurveReading :=
  if pool.size < 424 || config.size < 272 then none
  else if !startsWith pool (anchorDiscriminator "VirtualPool") then none
  else if !startsWith config (anchorDiscriminator "PoolConfig") then none else
  let baseReserve := readLE pool 232 8
  let quoteReserve := readLE pool 240 8
  let sqrtPrice := readLE pool 280 16
  let migrated := byteAt pool 305 == 1
  let threshold := readLE config 264 8
  some {
    pad := .meteoraDbc, baseMint := some (slice pool 136 32),
    quoteIsSol := base58Decode32 wrappedSol == some (slice config 8 32),
    graduated := migrated || (0 < threshold && threshold ≤ quoteReserve),
    raised := quoteReserve, progressBps := boundedBps quoteReserve threshold,
    tokensLeft := baseReserve, pricing := .spot (sqrtPrice * sqrtPrice) (2 ^ 128) }

/-! ## The verdict, the same for every launchpad -/

structure LaunchpadVerdict where
  liquidityUsd : Nat
  liquidityPass : Bool
  tradable : Bool
  priced : Bool
  maxOut : Nat
  quoteWithinCurve : Bool
  deriving Repr

def LaunchpadVerdict.allowed (v : LaunchpadVerdict) : Bool :=
  v.liquidityPass && v.tradable && v.priced && v.quoteWithinCurve

/-- A curve token passes when the curve still trades in SOL, Lean can price it, its real SOL meets
    the trader's minimum, and the routed quote promises no more than the curve can give. -/
def launchpadVerdict (r : CurveReading) (spend solPriceMicroUsd minLiquidityUsd quotedOut : Nat) :
    LaunchpadVerdict :=
  let liquidityUsd := r.raised * solPriceMicroUsd / 1000000000000000
  let maxOut := r.maxOut spend
  { liquidityUsd, maxOut
    liquidityPass := minLiquidityUsd ≤ liquidityUsd
    tradable := !r.graduated && r.quoteIsSol && 0 < r.tokensLeft
    priced := r.pricing != .unknown
    quoteWithinCurve := quotedOut ≤ maxOut }

/-! ## What the aggregator guarantees -/

theorem maxOut_le_tokensLeft (r : CurveReading) (spend : Nat) : r.maxOut spend ≤ r.tokensLeft :=
  Nat.min_le_right _ _

theorem boundedBps_le (part whole : Nat) : boundedBps part whole ≤ 10000 := by
  unfold boundedBps; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

theorem readingOfPump_progress_le (c : PumpCurve) : (readingOfPump c).progressBps ≤ 10000 :=
  Nat.min_le_left _ _

/-- On a constant-product curve the exact output never beats buying everything at the spot price. -/
theorem constantProduct_le_spot (q b spend : Nat) (hq : 0 < q) :
    Pricing.bound (.constantProduct q b) spend ≤ Pricing.bound (.spot q b) spend := by
  simp only [Pricing.bound, Nat.pos_iff_ne_zero.mp hq, ↓reduceIte]
  exact Nat.div_le_div_left (Nat.le_add_right q spend) hq

/-- Pump.fun's curve reading prices a buy exactly as `curveBuyOut` does. -/
theorem pump_maxOut_eq (c : PumpCurve) (spend : Nat) :
    (readingOfPump c).maxOut spend = min (spend * c.virtualTokens / (c.virtualSol + spend)) c.realTokens := rfl

/-- An unpriced curve allows no buy at all. -/
theorem unknown_never_allowed (r : CurveReading) (h : r.pricing = .unknown) (spend sol lo out : Nat) :
    (launchpadVerdict r spend sol lo out).allowed = false := by
  simp [launchpadVerdict, LaunchpadVerdict.allowed, h]

/-- What a passing verdict entails, on any launchpad. -/
theorem launchpad_pass_implies (r : CurveReading) (spend sol lo out : Nat)
    (h : (launchpadVerdict r spend sol lo out).allowed = true) :
    r.graduated = false ∧ r.quoteIsSol = true ∧ 0 < r.tokensLeft ∧ r.pricing ≠ .unknown ∧
    out ≤ r.tokensLeft ∧ lo ≤ r.raised * sol / 1000000000000000 := by
  simp only [launchpadVerdict, LaunchpadVerdict.allowed, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hl, ⟨hg, hq⟩, ht⟩, hp⟩, hw⟩ := h
  exact ⟨hg, hq, ht, hp, Nat.le_trans hw (maxOut_le_tokensLeft r spend), hl⟩

end Bound
