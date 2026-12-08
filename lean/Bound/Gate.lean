namespace Bound

/-- A decoded mint account. "assessed" is false when token extensions are not decoded. -/
structure MintFacts where
  mintAuthorityActive : Bool
  freezeAuthorityActive : Bool
  extensionsAssessed : Bool
  deriving Repr, DecidableEq

structure AuthorityPolicy where
  blockMintAuthority : Bool
  blockFreezeAuthority : Bool
  blockUnassessedExtensions : Bool
  deriving Repr, DecidableEq

def mintAllowed (p : AuthorityPolicy) (f : MintFacts) : Bool :=
  !p.blockMintAuthority || !f.mintAuthorityActive

def freezeAllowed (p : AuthorityPolicy) (f : MintFacts) : Bool :=
  !p.blockFreezeAuthority || !f.freezeAuthorityActive

def extensionsAllowed (p : AuthorityPolicy) (f : MintFacts) : Bool :=
  !p.blockUnassessedExtensions || f.extensionsAssessed

/-- This gate covers authority facts only. It makes no claim about price or liquidity. -/
def authorityGate (p : AuthorityPolicy) (f : MintFacts) : Bool :=
  mintAllowed p f && freezeAllowed p f && extensionsAllowed p f

theorem pass_implies_mint_allowed (p : AuthorityPolicy) (f : MintFacts)
    (h : authorityGate p f = true) : mintAllowed p f = true := by
  simp only [authorityGate, Bool.and_eq_true] at h
  exact h.1.1

theorem pass_implies_freeze_allowed (p : AuthorityPolicy) (f : MintFacts)
    (h : authorityGate p f = true) : freezeAllowed p f = true := by
  simp only [authorityGate, Bool.and_eq_true] at h
  exact h.1.2

theorem pass_implies_extensions_allowed (p : AuthorityPolicy) (f : MintFacts)
    (h : authorityGate p f = true) : extensionsAllowed p f = true := by
  simp only [authorityGate, Bool.and_eq_true] at h
  exact h.2

/-- The market condition: reported (or curve) liquidity in whole dollars meets the minimum.
    The liquidity figure itself comes from market data or from Lean's curve reader. -/
def marketAllowed (minLiquidityUsd liquidityUsd : Nat) : Bool := minLiquidityUsd <= liquidityUsd

/-- An inspection passes when the authority gate holds and the market condition is met. -/
def inspectionPass (p : AuthorityPolicy) (f : MintFacts) (minLiquidityUsd liquidityUsd : Nat) : Bool :=
  authorityGate p f && marketAllowed minLiquidityUsd liquidityUsd

theorem inspection_pass_implies_gate (p : AuthorityPolicy) (f : MintFacts) (lo l : Nat)
    (h : inspectionPass p f lo l = true) : authorityGate p f = true := by
  simp only [inspectionPass, Bool.and_eq_true] at h
  exact h.1

theorem inspection_pass_implies_market (p : AuthorityPolicy) (f : MintFacts) (lo l : Nat)
    (h : inspectionPass p f lo l = true) : lo ≤ l := by
  simp only [inspectionPass, marketAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end Bound
