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

end Bound
