import Bound.Bytes

namespace Bound

/-! Pump.fun bonding curves. A token that has not graduated has no pool, so market data shows no
    liquidity. Lean reads the curve account itself: its reserves, how far it has sold, the SOL a
    buyer can actually trade against, and the most tokens a buy could return. -/

/-- sha256("account:BondingCurve")[0..8] -/
def pumpCurveDiscriminator : List Nat := [0x17, 0xb7, 0xf8, 0x37, 0x60, 0xd8, 0xac, 0x60]

/-- Pump.fun's starting real token reserve: 793.1M tokens at 6 decimals. -/
def pumpInitialRealTokens : Nat := 793100000000000

structure PumpCurve where
  virtualTokens : Nat
  virtualSol : Nat
  realTokens : Nat
  realSol : Nat
  totalSupply : Nat
  complete : Bool
  deriving Repr, DecidableEq

def decodePumpCurve (data : Array UInt8) : Option PumpCurve :=
  if data.size < 49 then none
  else if !(List.range 8).all (fun i => byteAt data i == pumpCurveDiscriminator.getD i 0) then none
  else
    let c : PumpCurve := {
      virtualTokens := readLE data 8 8
      virtualSol := readLE data 16 8
      realTokens := readLE data 24 8
      realSol := readLE data 32 8
      totalSupply := readLE data 40 8
      complete := byteAt data 48 == 1 }
    -- A sane curve: positive virtual reserves that cover the real ones.
    if c.virtualSol == 0 || c.virtualTokens == 0 || c.realTokens > c.virtualTokens ||
       c.realSol > c.virtualSol then none else some c

/-- Tokens a buy of `lamports` returns on the constant-product curve before fees, rounded in the
    curve's favour and capped by the real tokens left to sell. -/
def curveBuyOut (c : PumpCurve) (lamports : Nat) : Nat :=
  let k := c.virtualSol * c.virtualTokens
  let newSol := c.virtualSol + lamports
  let ideal := c.virtualTokens - (k + newSol - 1) / newSol
  min ideal c.realTokens

/-- Share of the sellable supply already bought, in basis points. -/
def curveProgressBps (c : PumpCurve) : Nat :=
  if c.realTokens >= pumpInitialRealTokens then 0
  else (pumpInitialRealTokens - c.realTokens) * 10000 / pumpInitialRealTokens

/-- SOL actually held by the curve, in whole US dollars, from a SOL price in micro-dollars. -/
def curveLiquidityUsd (c : PumpCurve) (solPriceMicroUsd : Nat) : Nat :=
  c.realSol * solPriceMicroUsd / 1000000000000000

structure CurveVerdict where
  liquidityUsd : Nat
  liquidityPass : Bool
  tradable : Bool
  maxOut : Nat
  quoteWithinCurve : Bool
  deriving Repr

/-- A curve token passes the market check when the curve still trades, its real SOL meets the
    trader's minimum, and the routed quote does not promise more than the curve can give. -/
def curveVerdict (c : PumpCurve) (spend solPriceMicroUsd minLiquidityUsd quotedOut : Nat) :
    CurveVerdict :=
  let liquidityUsd := curveLiquidityUsd c solPriceMicroUsd
  let maxOut := curveBuyOut c spend
  { liquidityUsd, maxOut
    liquidityPass := minLiquidityUsd <= liquidityUsd
    tradable := !c.complete
    quoteWithinCurve := quotedOut <= maxOut }

def curveAllowed (v : CurveVerdict) : Bool := v.liquidityPass && v.tradable && v.quoteWithinCurve

/-! ### Curve proofs -/

theorem ceilDiv_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ (a + b - 1) / b * b := by
  have := Nat.lt_div_mul_add (a := a + b - 1) (b := b) hb
  have := Nat.div_add_mod (a + b - 1) b
  have := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at *
  omega

theorem ceilDiv_le (a b c : Nat) (hb : 0 < b) (h : a ≤ b * c) : (a + b - 1) / b ≤ c := by
  have : (a + b - 1) / b < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul hb, Nat.add_mul, Nat.one_mul]
    have : b * c = c * b := Nat.mul_comm _ _
    omega
  omega

/-- A buy never decreases the virtual invariant `k = virtualSol * virtualTokens`. -/
theorem curve_buy_keeps_k (c : PumpCurve) (lamports : Nat) (hs : 0 < c.virtualSol) :
    c.virtualSol * c.virtualTokens ≤
      (c.virtualSol + lamports) * (c.virtualTokens - curveBuyOut c lamports) := by
  unfold curveBuyOut
  simp only
  have hpos : 0 < c.virtualSol + lamports := by omega
  have hk := ceilDiv_mul_ge (c.virtualSol * c.virtualTokens) (c.virtualSol + lamports) hpos
  -- the ceiling quotient never exceeds the old token reserve
  have hq := ceilDiv_le (c.virtualSol * c.virtualTokens) (c.virtualSol + lamports) c.virtualTokens
    hpos (Nat.mul_le_mul_right _ (by omega))
  generalize hQ : (c.virtualSol * c.virtualTokens + (c.virtualSol + lamports) - 1) /
      (c.virtualSol + lamports) = Q at hk hq
  have hmin : c.virtualTokens - min (c.virtualTokens - Q) c.realTokens ≥ Q := by omega
  calc c.virtualSol * c.virtualTokens ≤ Q * (c.virtualSol + lamports) := hk
    _ = (c.virtualSol + lamports) * Q := Nat.mul_comm _ _
    _ ≤ (c.virtualSol + lamports) * (c.virtualTokens - min (c.virtualTokens - Q) c.realTokens) :=
        Nat.mul_le_mul_left _ hmin

/-- A buy never returns more tokens than the curve has left to sell. -/
theorem curve_buy_within_real (c : PumpCurve) (lamports : Nat) :
    curveBuyOut c lamports ≤ c.realTokens := by
  unfold curveBuyOut; exact Nat.min_le_right _ _

/-- Spending nothing buys nothing. -/
theorem curve_buy_zero (c : PumpCurve) (hs : 0 < c.virtualSol) : curveBuyOut c 0 = 0 := by
  unfold curveBuyOut
  simp only [Nat.add_zero]
  have : (c.virtualSol * c.virtualTokens + c.virtualSol - 1) / c.virtualSol = c.virtualTokens := by
    have h1 : c.virtualSol * c.virtualTokens + c.virtualSol - 1 =
        (c.virtualSol - 1) + c.virtualTokens * c.virtualSol := by
      rw [Nat.mul_comm]; omega
    rw [h1, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega)]
    omega
  rw [this]; simp

/-- Progress is a share: never more than 100%. -/
theorem curve_progress_le (c : PumpCurve) : curveProgressBps c ≤ 10000 := by
  unfold curveProgressBps
  split
  · omega
  · apply Nat.div_le_of_le_mul
    have : pumpInitialRealTokens - c.realTokens ≤ pumpInitialRealTokens := Nat.sub_le _ _
    have := Nat.mul_le_mul_right 10000 this
    rw [Nat.mul_comm pumpInitialRealTokens 10000] at this
    exact this

/-- A passing curve verdict means the curve has not graduated and the quote is within reach. -/
theorem curve_pass_implies (v : CurveVerdict) (h : curveAllowed v = true) :
    v.liquidityPass = true ∧ v.tradable = true ∧ v.quoteWithinCurve = true := by
  simp only [curveAllowed, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Bound
