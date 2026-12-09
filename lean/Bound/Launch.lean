/-
LeanPad · a launch: what a creator states, what must be true of it, and what follows.

  `Launch`    the numbers a creator states for a coin on the LeanPad curve
  `Valid`     what those numbers must satisfy; a yes or no Lean works out with `decide`
  `step`      one instruction of the on-chain program, as a function on the curve's state
  `run`       any list of instructions, in any order, failed ones changing nothing
  `Promises`  everything LeanPad promises about a coin launched from a valid launch
  `bound`     the one theorem: stated and valid, so every promise holds

A coin lives in two phases. On the curve it trades against virtual reserves until its real SOL reaches the
graduation target; then the curve locks. `migrate`, which anyone can call, turns the curve into a pool:
every lamport of real SOL and a matching amount of tokens, at no lower a price than the curve's last.
The rest of the tokens are burned. The pool trades on its real reserves, and no instruction takes them out.

A launch certificate is three lines on top of this file:

  def launch : Launch := { … }
  theorem stated : launch.Valid := by decide
  theorem proven : Promises launch := bound launch stated

The on-chain program in `onchain/BoundLaunch.lean` uses the same formulas on `UInt64` with checked
arithmetic. That the program follows this model is tested in LiteSVM, not proven.
-/
import Bound.Gate

set_option linter.unusedSimpArgs false

namespace Bound.Launch

/-- The most a trade pays in fees: 1%. -/
def maxFeeBps : Nat := 100

/-- The largest number an on-chain `u64` holds. -/
def u64Max : Nat := 18446744073709551615

/-- What a creator states. Amounts are raw units: lamports for SOL, base units for the coin. -/
structure Launch where
  /-- The coin's decimals. -/
  decimals : Nat := 6
  /-- The virtual SOL reserve the curve opens with. -/
  virtualSol : Nat
  /-- The virtual token reserve the curve opens with. -/
  virtualTokens : Nat
  /-- The tokens the curve can sell. -/
  curveSupply : Nat
  /-- The tokens kept for the pool at migration. What the pool does not need is burned. -/
  poolReserve : Nat
  /-- The fee on every trade, in basis points. -/
  feeBps : Nat
  /-- The real SOL at which the curve graduates. -/
  graduationSol : Nat
  deriving Repr, DecidableEq

/-- The whole supply, minted once at launch. Nothing can mint more. -/
def Launch.totalSupply (l : Launch) : Nat := l.curveSupply + l.poolReserve

/-- Stated well.

* The curve reaches its target before it sells out: selling the whole curve supply, without fees or
  rounding, raises `virtualSol * curveSupply / (virtualTokens - curveSupply)`.
* The pool reserve covers migration: the pool never needs more tokens than the curve's virtual reserve.
* The pool gets tokens: at the target, the curve's price leaves the pool at least one token. -/
def Launch.Valid (l : Launch) : Prop :=
  l.decimals ≤ 9 ∧ 0 < l.virtualSol ∧ 0 < l.curveSupply ∧ l.curveSupply < l.virtualTokens ∧
  l.virtualTokens ≤ u64Max ∧ l.feeBps ≤ maxFeeBps ∧ 0 < l.graduationSol ∧
  l.virtualSol + l.graduationSol ≤ u64Max ∧
  l.graduationSol * (l.virtualTokens - l.curveSupply) ≤ l.virtualSol * l.curveSupply ∧
  l.virtualTokens ≤ l.curveSupply + l.poolReserve ∧ l.curveSupply + l.poolReserve ≤ u64Max ∧
  l.virtualSol ≤ l.graduationSol * (l.virtualTokens - l.curveSupply - 1)

instance (l : Launch) : Decidable l.Valid := by
  unfold Launch.Valid
  infer_instance

/-- The program's numbers for one coin.

`vSol` and `vTok` are the reserves trades price against: virtual on the curve, real in the pool.
`held` is the program's token account, `sold` what is outside it, `burned` what migration burned.
`vault` is what the account holds above its rent. -/
structure State where
  vSol : Nat
  vTok : Nat
  realSol : Nat
  sold : Nat
  held : Nat
  burned : Nat
  fees : Nat
  vault : Nat
  complete : Bool
  migrated : Bool
  deriving Repr, DecidableEq

/-- The state right after the launch instruction. -/
def start (l : Launch) : State :=
  { vSol := l.virtualSol, vTok := l.virtualTokens, realSol := 0, sold := 0, held := l.totalSupply,
    burned := 0, fees := 0, vault := 0, complete := false, migrated := false }

/-- The instructions anyone can send after launch. -/
inductive Action where
  | buy (lamportsIn minTokensOut : Nat)
  | sell (tokensIn minLamportsOut : Nat)
  | claim
  | migrate
  deriving Repr, DecidableEq

/-- The fee on an amount, rounded down. -/
def feeOf (amount bps : Nat) : Nat := amount * bps / 10000

/-- Tokens out for `net` lamports in, rounded down. -/
def buyOut (s : State) (net : Nat) : Nat := net * s.vTok / (s.vSol + net)

/-- Lamports out, before the fee, for `t` tokens in, rounded down. -/
def sellGross (s : State) (t : Nat) : Nat := t * s.vSol / (s.vTok + t)

/-- The tokens the pool gets at migration: the real SOL at the curve's last price, rounded down. -/
def poolTokens (s : State) : Nat := s.realSol * s.vTok / s.vSol

/-- One instruction. `none` is a failed transaction. -/
def step (l : Launch) (s : State) : Action → Option State
  | .buy lamportsIn minOut =>
    let fee := feeOf lamportsIn l.feeBps
    let net := lamportsIn - fee
    let out := buyOut s net
    if (s.complete = false ∨ s.migrated = true) ∧ 0 < lamportsIn ∧ 0 < out ∧ out < s.vTok ∧ minOut ≤ out ∧
        (s.migrated = true ∨ s.sold + out ≤ l.curveSupply) then
      some { s with
        vSol := s.vSol + net, vTok := s.vTok - out, realSol := s.realSol + net, sold := s.sold + out,
        held := s.held - out, fees := s.fees + fee, vault := s.vault + lamportsIn,
        complete := s.complete || decide (l.graduationSol ≤ s.realSol + net) }
    else none
  | .sell t minOut =>
    let gross := sellGross s t
    let fee := feeOf gross l.feeBps
    let net := gross - fee
    if (s.complete = false ∨ s.migrated = true) ∧ 0 < t ∧ t ≤ s.sold ∧ gross ≤ s.realSol ∧ gross < s.vSol ∧
        0 < net ∧ minOut ≤ net then
      some { s with
        vSol := s.vSol - gross, vTok := s.vTok + t, realSol := s.realSol - gross, sold := s.sold - t,
        held := s.held + t, fees := s.fees + fee, vault := s.vault - net }
    else none
  | .claim => some { s with fees := 0, vault := s.vault - s.fees }
  | .migrate =>
    let tokens := poolTokens s
    if s.complete = true ∧ s.migrated = false ∧ 0 < tokens ∧ tokens ≤ s.held ∧ 0 < s.realSol then
      some { s with
        vSol := s.realSol, vTok := tokens, held := tokens, burned := s.burned + (s.held - tokens), migrated := true }
    else none

/-- A failed transaction changes nothing. -/
def apply (l : Launch) (s : State) (a : Action) : State := (step l s a).getD s

/-- Any instructions, in any order. -/
def run (l : Launch) (s : State) : List Action → State
  | [] => s
  | a :: as => run l (apply l s a) as

/-- What the program pays the creator on a claim. -/
def claimPaid (s : State) : Nat := s.fees

/-- The mint a launch leaves behind: mint authority revoked after the one mint, no freeze authority. -/
def launchMint : MintFacts :=
  { mintAuthorityActive := false, freezeAuthorityActive := false, extensionsAssessed := true }

/-- LeanPad's strictest rules for a mint. -/
def strictest : AuthorityPolicy :=
  { blockMintAuthority := true, blockFreezeAuthority := true, blockUnassessedExtensions := true }

/-! ### Arithmetic the promises rest on -/

theorem feeOf_le (amount bps : Nat) (h : bps ≤ 10000) : feeOf amount bps ≤ amount := by
  unfold feeOf
  apply Nat.div_le_of_le_mul
  have : amount * bps ≤ amount * 10000 := Nat.mul_le_mul_left amount h
  rw [Nat.mul_comm 10000 amount]
  exact this

theorem feeOf_capped (amount bps : Nat) (h : bps ≤ maxFeeBps) : feeOf amount bps * 100 ≤ amount := by
  unfold feeOf maxFeeBps at *
  have h1 : amount * bps / 10000 * 10000 ≤ amount * bps := Nat.div_mul_le_self _ _
  have h2 : amount * bps ≤ amount * 100 := Nat.mul_le_mul_left amount h
  omega

/-- A buy never lowers `vSol * vTok`. -/
theorem buy_keeps_k (s : State) (net : Nat) :
    s.vSol * s.vTok ≤ (s.vSol + net) * (s.vTok - buyOut s net) := by
  unfold buyOut
  by_cases hz : s.vSol + net = 0
  · have : s.vSol = 0 := by omega
    simp [this]
  · have hmul : net * s.vTok / (s.vSol + net) * (s.vSol + net) ≤ net * s.vTok :=
      Nat.div_mul_le_self _ _
    rw [Nat.mul_sub_left_distrib]
    have hsub : (s.vSol + net) * (net * s.vTok / (s.vSol + net)) ≤ net * s.vTok := by
      rw [Nat.mul_comm]; exact hmul
    have hexp : (s.vSol + net) * s.vTok = s.vSol * s.vTok + net * s.vTok := Nat.add_mul _ _ _
    omega

/-- A sell never lowers `vSol * vTok`. -/
theorem sell_keeps_k (s : State) (t : Nat) :
    s.vSol * s.vTok ≤ (s.vSol - sellGross s t) * (s.vTok + t) := by
  unfold sellGross
  have hmul : t * s.vSol / (s.vTok + t) * (s.vTok + t) ≤ t * s.vSol := Nat.div_mul_le_self _ _
  rw [Nat.sub_mul]
  have hexp : s.vSol * (s.vTok + t) = s.vSol * s.vTok + s.vSol * t := Nat.mul_add _ _ _
  have hc : t * s.vSol = s.vSol * t := Nat.mul_comm _ _
  omega

/-- The pool never gets more tokens than the curve's token reserve. -/
theorem poolTokens_le (s : State) (h : s.realSol ≤ s.vSol) : poolTokens s ≤ s.vTok := by
  unfold poolTokens
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right _ h

/-- The pool's price is at least the curve's last price: `vSol / vTok ≤ realSol / poolTokens`. -/
theorem poolTokens_price (s : State) : s.vSol * poolTokens s ≤ s.realSol * s.vTok := by
  unfold poolTokens
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

/-! ### The invariant every reachable state keeps -/

/-- What stays true of the program's numbers, whatever is traded, on the curve and in the pool. -/
structure Inv (l : Launch) (s : State) : Prop where
  vault_exact : s.vault = s.realSol + s.fees
  supply_conserved : s.held + s.sold + s.burned = l.totalSupply
  curve_vsol : s.migrated = false → s.vSol = l.virtualSol + s.realSol
  curve_vtok : s.migrated = false → s.vTok + s.sold = l.virtualTokens
  curve_cap : s.migrated = false → s.sold ≤ l.curveSupply
  curve_unburned : s.migrated = false → s.burned = 0
  curve_k : s.migrated = false → l.virtualSol * l.virtualTokens ≤ s.vSol * s.vTok
  curve_graduated : s.migrated = false → s.complete = true → l.graduationSol ≤ s.realSol
  pool_vsol : s.migrated = true → s.vSol = s.realSol
  pool_vtok : s.migrated = true → s.vTok = s.held
  pool_reserves : s.migrated = true → 0 < s.realSol ∧ 0 < s.vTok
  pool_graduated : s.migrated = true → s.complete = true

theorem inv_start (l : Launch) : Inv l (start l) := by
  constructor <;> simp [start, Launch.totalSupply]

/-- Facts about a state, rewritten once its phase is known. -/
macro "phase_simp" hm:term : tactic =>
  `(tactic| simp only [$hm:term, Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies, implies_true, forall_const,
      or_false, false_or, Bool.false_or, Bool.true_or, Bool.or_false, decide_eq_true_eq, true_and, and_true] at *)

theorem inv_step (l : Launch) (hv : l.Valid) (s s' : State) (a : Action)
    (hs : Inv l s) (h : step l s a = some s') : Inv l s' := by
  have hfee : l.feeBps ≤ 10000 := by unfold Launch.Valid maxFeeBps at hv; omega
  unfold Launch.Valid at hv
  obtain ⟨_, _, _, hcs, _, _, _, _, _, hres, _, _⟩ := hv
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := hs
  unfold Launch.totalSupply at i2
  cases a with
  | buy x m =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨hph, _, _, hlt, _, hcap⟩ := hc
      injection h with h
      subst h
      have hf := feeOf_le x l.feeBps hfee
      have hk := buy_keeps_k s (x - feeOf x l.feeBps)
      cases hm : s.migrated
      · phase_simp hm
        constructor <;> simp only [Launch.totalSupply, hm, hph, Bool.false_or, Bool.false_eq_true, Bool.true_eq_false, false_implies,
          true_implies, decide_eq_true_eq] <;> first | omega | (intro; omega) | exact Nat.le_trans i7 hk | exact id
      · phase_simp hm
        constructor <;> simp only [Launch.totalSupply, hm, i12, Bool.true_or, Bool.false_eq_true, Bool.true_eq_false, false_implies,
          true_implies, and_true, true_and] <;> first | omega | (refine ⟨?_, ?_⟩ <;> omega)
    · contradiction
  | sell t m =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨hph, _, hts, hgr, hlt, _, _⟩ := hc
      injection h with h
      subst h
      have hf := feeOf_le (sellGross s t) l.feeBps hfee
      have hk := sell_keeps_k s t
      cases hm : s.migrated
      · phase_simp hm
        constructor <;> simp only [Launch.totalSupply, hm, hph, Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies] <;>
          first | omega | (intro h; cases h) | exact Nat.le_trans i7 hk
      · phase_simp hm
        constructor <;> simp only [Launch.totalSupply, hm, i12, Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies,
          and_true, true_and] <;> first | omega | (refine ⟨?_, ?_⟩ <;> omega)
    · contradiction
  | claim =>
    simp only [step] at h
    injection h with h
    subst h
    exact ⟨by simp only; omega, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩
  | migrate =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨hcomp, hm, hpos, hle, hreal⟩ := hc
      injection h with h
      subst h
      constructor <;> simp only [Launch.totalSupply, hm, hcomp, Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies,
        and_true, true_and, Bool.not_eq_false] <;> first | omega | (refine ⟨?_, ?_⟩ <;> omega) | rfl | trivial
    · contradiction

theorem inv_apply (l : Launch) (hv : l.Valid) (s : State) (a : Action) (hs : Inv l s) :
    Inv l (apply l s a) := by
  unfold apply
  cases h : step l s a with
  | none => simpa using hs
  | some s' => simpa using inv_step l hv s s' a hs h

theorem inv_run (l : Launch) (hv : l.Valid) (s : State) (hs : Inv l s) (actions : List Action) :
    Inv l (run l s actions) := by
  induction actions generalizing s with
  | nil => simpa [run] using hs
  | cons a as ih => exact ih (apply l s a) (inv_apply l hv s a hs)

theorem inv_reachable (l : Launch) (hv : l.Valid) (actions : List Action) :
    Inv l (run l (start l) actions) :=
  inv_run l hv (start l) (inv_start l) actions

/-! ### Phases -/

theorem step_keeps_complete (l : Launch) (s s' : State) (a : Action) (hc : s.complete = true)
    (h : step l s a = some s') : s'.complete = true := by
  cases a <;> simp only [step] at h <;> (try split at h) <;> (try contradiction) <;>
    (injection h with h; subst h; simp [hc])

theorem step_keeps_migrated (l : Launch) (s s' : State) (a : Action) (hm : s.migrated = true)
    (h : step l s a = some s') : s'.migrated = true := by
  cases a <;> simp only [step] at h <;> (try split at h) <;> (try contradiction) <;>
    (injection h with h; subst h; simp [hm])

theorem run_keeps_complete (l : Launch) (s : State) (hc : s.complete = true) (actions : List Action) :
    (run l s actions).complete = true := by
  induction actions generalizing s with
  | nil => simpa [run] using hc
  | cons a as ih =>
    apply ih
    unfold apply
    cases h : step l s a with
    | none => simpa using hc
    | some s' => simpa using step_keeps_complete l s s' a hc h

theorem run_keeps_migrated (l : Launch) (s : State) (hm : s.migrated = true) (actions : List Action) :
    (run l s actions).migrated = true := by
  induction actions generalizing s with
  | nil => simpa [run] using hm
  | cons a as ih =>
    apply ih
    unfold apply
    cases h : step l s a with
    | none => simpa using hm
    | some s' => simpa using step_keeps_migrated l s s' a hm h

theorem no_trade_until_migration (l : Launch) (s : State) (hc : s.complete = true) (hm : s.migrated = false) :
    (∀ x y, step l s (.buy x y) = none) ∧ (∀ x y, step l s (.sell x y) = none) := by
  constructor <;> intro x y <;> simp [step, hc, hm]

theorem migrate_once (l : Launch) (s : State) (hm : s.migrated = true) : step l s .migrate = none := by
  simp [step, hm]

/-- Once a reachable curve graduates, `migrate` succeeds, whoever sends it. -/
theorem migration_possible (l : Launch) (hv : l.Valid) (actions : List Action)
    (hc : (run l (start l) actions).complete = true) (hm : (run l (start l) actions).migrated = false) :
    (step l (run l (start l) actions) .migrate).isSome = true := by
  have hi := inv_reachable l hv actions
  generalize run l (start l) actions = s at *
  obtain ⟨_, i2, i3, i4, i5, i6, _, i8, _, _, _, _⟩ := hi
  unfold Launch.Valid Launch.totalSupply at *
  obtain ⟨_, _, _, hcs, _, _, hgpos, _, _, hres, _, hpool⟩ := hv
  have hvs := i3 hm
  have hvt := i4 hm
  have hcap := i5 hm
  have hb := i6 hm
  have hg := i8 hm hc
  have hreal : 0 < s.realSol := by omega
  have hd : l.virtualTokens - l.curveSupply - 1 + 1 ≤ s.vTok := by omega
  have h1 : s.realSol * (l.virtualTokens - l.curveSupply - 1 + 1) ≤ s.realSol * s.vTok := Nat.mul_le_mul_left _ hd
  have h2 : l.graduationSol * (l.virtualTokens - l.curveSupply - 1) ≤
      s.realSol * (l.virtualTokens - l.curveSupply - 1) := Nat.mul_le_mul_right _ hg
  rw [Nat.mul_add, Nat.mul_one] at h1
  have hge : s.vSol ≤ s.realSol * s.vTok := by omega
  have hpos : 0 < poolTokens s := by
    unfold poolTokens
    exact Nat.div_pos hge (by omega)
  have hle : poolTokens s ≤ s.held := by
    have := poolTokens_le s (by omega)
    omega
  simp [step, hc, hm, hpos, hle, hreal]

theorem migrate_facts (l : Launch) (s s' : State) (h : step l s .migrate = some s') :
    s'.vault = s.vault ∧ s'.realSol = s.realSol ∧ s'.fees = s.fees ∧ s'.sold = s.sold ∧
    s'.vSol = s.realSol ∧ s'.vTok = s'.held ∧ s'.held + s'.burned = s.held + s.burned ∧
    s.vSol * s'.vTok ≤ s'.vSol * s.vTok := by
  simp only [step] at h
  split at h
  · rename_i hc
    obtain ⟨_, _, _, hle, _⟩ := hc
    injection h with h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, poolTokens_price s⟩
    show poolTokens s + (s.burned + (s.held - poolTokens s)) = s.held + s.burned
    omega
  · contradiction

theorem claim_facts (l : Launch) (s s' : State) (h : step l s .claim = some s') :
    s'.realSol = s.realSol ∧ s'.held = s.held ∧ s'.vSol = s.vSol ∧ s'.vTok = s.vTok ∧ s'.vault = s.vault - s.fees := by
  simp only [step] at h
  injection h with h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Single trades -/

theorem buy_respects_min (l : Launch) (s s' : State) (lamportsIn minOut : Nat)
    (h : step l s (.buy lamportsIn minOut) = some s') :
    minOut ≤ s'.sold - s.sold ∧ s'.vault = s.vault + lamportsIn ∧ s.vSol * s.vTok ≤ s'.vSol * s'.vTok := by
  simp only [step] at h
  split at h
  · rename_i hc
    obtain ⟨_, _, _, _, hmin, _⟩ := hc
    injection h with h
    subst h
    exact ⟨by show minOut ≤ s.sold + _ - s.sold; omega, rfl, buy_keeps_k s _⟩
  · contradiction

theorem sell_respects_min (l : Launch) (s s' : State) (t minOut : Nat)
    (hv : s.vault = s.realSol + s.fees)
    (h : step l s (.sell t minOut) = some s') :
    minOut ≤ s.vault - s'.vault ∧ s.vault - s'.vault ≤ s.realSol ∧ s'.sold + t = s.sold ∧
    s.vSol * s.vTok ≤ s'.vSol * s'.vTok := by
  have hle : ∀ g f : Nat, g - f ≤ g := fun g f => Nat.sub_le g f
  simp only [step] at h
  split at h
  · rename_i hc
    obtain ⟨_, _, hts, hgr, _, hpos, hmin⟩ := hc
    injection h with h
    subst h
    have := hle (sellGross s t) (feeOf (sellGross s t) l.feeBps)
    refine ⟨?_, ?_, ?_, sell_keeps_k s t⟩
    · show minOut ≤ s.vault - (s.vault - _); omega
    · show s.vault - (s.vault - _) ≤ s.realSol; omega
    · show s.sold - t + t = s.sold; omega
  · contradiction

theorem sell_step_keeps_k (l : Launch) (s s' : State) (t minOut : Nat)
    (h : step l s (.sell t minOut) = some s') : s.vSol * s.vTok ≤ s'.vSol * s'.vTok := by
  simp only [step] at h
  split at h
  · injection h with h
    subst h
    exact sell_keeps_k s t
  · contradiction

/-! ### The promises -/

/-- Everything LeanPad promises about a coin launched from the definition `l`. -/
structure Promises (l : Launch) : Prop where
  /-- Vault · Whatever is traded, in whatever order, the program holds every lamport of reserve and fees it owes. -/
  vault_always_covers : ∀ actions,
    (run l (start l) actions).vault = (run l (start l) actions).realSol + (run l (start l) actions).fees
  /-- Supply · Every token minted at launch is held by the program, held by a trader or burned. None appears from nowhere. -/
  supply_is_conserved : ∀ actions,
    (run l (start l) actions).held + (run l (start l) actions).sold + (run l (start l) actions).burned = l.totalSupply
  /-- Supply · The curve never sells more than its supply. -/
  curve_sells_at_most_its_supply : ∀ actions, (run l (start l) actions).migrated = false →
    (run l (start l) actions).sold ≤ l.curveSupply
  /-- Curve · The coin never trades below its opening price while on the curve. -/
  never_below_open : ∀ actions, (run l (start l) actions).migrated = false →
    l.virtualSol * (run l (start l) actions).vTok ≤ (run l (start l) actions).vSol * l.virtualTokens
  /-- Reserves · No buy and no sell, on the curve or in the pool, lowers the product of the reserves. -/
  trades_never_lower_k : ∀ s s',
    (∀ x y, step l s (.buy x y) = some s' → s.vSol * s.vTok ≤ s'.vSol * s'.vTok) ∧
    (∀ x y, step l s (.sell x y) = some s' → s.vSol * s.vTok ≤ s'.vSol * s'.vTok)
  /-- Reserves · The token reserve never runs dry, on the curve or in the pool. -/
  never_runs_dry : ∀ actions, 0 < (run l (start l) actions).vTok
  /-- Graduation · A graduated curve takes no buy and no sell until it migrates. -/
  locked_until_migration : ∀ s : State, s.complete = true → s.migrated = false →
    (∀ x y, step l s (.buy x y) = none) ∧ (∀ x y, step l s (.sell x y) = none)
  /-- Graduation · Once graduated, always graduated. -/
  graduation_is_final : ∀ s : State, s.complete = true → ∀ actions, (run l s actions).complete = true
  /-- Migration · Once the curve graduates, anyone can migrate it, and it always succeeds. -/
  migration_always_succeeds : ∀ actions, (run l (start l) actions).complete = true →
    (run l (start l) actions).migrated = false → (step l (run l (start l) actions) .migrate).isSome = true
  /-- Migration · Every lamport of the curve goes into the pool, and none leaves. -/
  migration_keeps_every_lamport : ∀ s s', step l s .migrate = some s' →
    s'.vault = s.vault ∧ s'.realSol = s.realSol ∧ s'.vSol = s.realSol ∧ s'.fees = s.fees
  /-- Migration · The pool opens at no lower a price than the curve's last. -/
  pool_opens_at_curve_price : ∀ s s', step l s .migrate = some s' → s.vSol * s'.vTok ≤ s'.vSol * s.vTok
  /-- Migration · The pool holds exactly its token reserve. Every other token the program held is burned, none is sold. -/
  migration_burns_the_rest : ∀ s s', step l s .migrate = some s' →
    s'.vTok = s'.held ∧ s'.held + s'.burned = s.held + s.burned ∧ s'.sold = s.sold
  /-- Migration · It happens once, and the pool is final. -/
  migration_is_final : ∀ s : State, s.migrated = true →
    step l s .migrate = none ∧ ∀ actions, (run l s actions).migrated = true
  /-- Pool · The pool's reserves are never drained to zero. -/
  pool_never_drains : ∀ actions, (run l (start l) actions).migrated = true →
    0 < (run l (start l) actions).realSol ∧ 0 < (run l (start l) actions).vTok
  /-- Pool · Liquidity is locked: no instruction but a trade moves the pool's reserves. Claims take only fees. -/
  liquidity_is_locked : ∀ s s', step l s .claim = some s' →
    s'.realSol = s.realSol ∧ s'.held = s.held ∧ s'.vSol = s.vSol ∧ s'.vTok = s.vTok
  /-- Trades · A buy delivers at least the tokens asked for, and the program keeps every lamport paid. -/
  buyer_gets_min : ∀ s s' x y, step l s (.buy x y) = some s' → y ≤ s'.sold - s.sold ∧ s'.vault = s.vault + x
  /-- Trades · A sell pays at least what was asked, never more than the real reserve, and takes back exactly the tokens sold. -/
  seller_gets_min : ∀ actions s' t y, step l (run l (start l) actions) (.sell t y) = some s' →
    y ≤ (run l (start l) actions).vault - s'.vault ∧
    (run l (start l) actions).vault - s'.vault ≤ (run l (start l) actions).realSol ∧
    s'.sold + t = (run l (start l) actions).sold
  /-- Fees · A trade pays at most 1% in fees. -/
  fee_is_capped : ∀ amount, feeOf amount l.feeBps * 100 ≤ amount
  /-- Fees · A claim pays exactly the fees and leaves the reserve as it was. -/
  claim_takes_only_fees : ∀ actions,
    (apply l (run l (start l) actions) .claim).realSol = (run l (start l) actions).realSol ∧
    (apply l (run l (start l) actions) .claim).vault = (run l (start l) actions).realSol ∧
    claimPaid (run l (start l) actions) = (run l (start l) actions).fees
  /-- Mint · The mint a launch leaves passes LeanPad's own strictest authority rules. -/
  passes_bound_gate : authorityGate strictest launchMint = true

/-- Stated and valid, so every promise holds. -/
theorem bound (l : Launch) (h : l.Valid) : Promises l := by
  have hv := h
  unfold Launch.Valid maxFeeBps at h
  obtain ⟨_, _, _, hcs, _, hfee, _, _, _, _, _, _⟩ := h
  refine
    { vault_always_covers := fun actions => (inv_reachable l hv actions).vault_exact
      supply_is_conserved := fun actions => (inv_reachable l hv actions).supply_conserved
      curve_sells_at_most_its_supply := fun actions hm => (inv_reachable l hv actions).curve_cap hm
      never_below_open := ?_
      trades_never_lower_k := fun s s' =>
        ⟨fun x y hs => (buy_respects_min l s s' x y hs).2.2, fun x y hs =>
          sell_step_keeps_k l s s' x y hs⟩
      never_runs_dry := ?_
      locked_until_migration := fun s hc hm => no_trade_until_migration l s hc hm
      graduation_is_final := fun s hc actions => run_keeps_complete l s hc actions
      migration_always_succeeds := fun actions hc hm => migration_possible l hv actions hc hm
      migration_keeps_every_lamport := fun s s' hs => by
        obtain ⟨h1, h2, h3, h4, h5, _⟩ := migrate_facts l s s' hs
        exact ⟨h1, h2, h5, h3⟩
      pool_opens_at_curve_price := fun s s' hs => (migrate_facts l s s' hs).2.2.2.2.2.2.2
      migration_burns_the_rest := fun s s' hs => by
        obtain ⟨_, _, _, h4, _, h6, h7, _⟩ := migrate_facts l s s' hs
        exact ⟨h6, h7, h4⟩
      migration_is_final := fun s hm => ⟨migrate_once l s hm, fun actions => run_keeps_migrated l s hm actions⟩
      pool_never_drains := fun actions hm => (inv_reachable l hv actions).pool_reserves hm
      liquidity_is_locked := fun s s' hs => by
        obtain ⟨h1, h2, h3, h4, _⟩ := claim_facts l s s' hs
        exact ⟨h1, h2, h3, h4⟩
      buyer_gets_min := fun s s' x y hs => ⟨(buy_respects_min l s s' x y hs).1, (buy_respects_min l s s' x y hs).2.1⟩
      seller_gets_min := fun actions s' t y hs => by
        obtain ⟨h1, h2, h3, _⟩ :=
          sell_respects_min l _ s' t y (inv_reachable l hv actions).vault_exact hs
        exact ⟨h1, h2, h3⟩
      fee_is_capped := fun amount => feeOf_capped amount l.feeBps hfee
      claim_takes_only_fees := ?_
      passes_bound_gate := rfl }
  · intro actions hm
    have hi := inv_reachable l hv actions
    have ht : (run l (start l) actions).vTok ≤ l.virtualTokens := by have := hi.curve_vtok hm; omega
    have hs : l.virtualSol ≤ (run l (start l) actions).vSol := by have := hi.curve_vsol hm; omega
    calc l.virtualSol * (run l (start l) actions).vTok
        ≤ (run l (start l) actions).vSol * (run l (start l) actions).vTok := Nat.mul_le_mul_right _ hs
      _ ≤ (run l (start l) actions).vSol * l.virtualTokens := Nat.mul_le_mul_left _ ht
  · intro actions
    have hi := inv_reachable l hv actions
    cases hm : (run l (start l) actions).migrated
    · have := hi.curve_vtok hm
      have := hi.curve_cap hm
      omega
    · exact (hi.pool_reserves hm).2
  · intro actions
    have hi := inv_reachable l hv actions
    have := hi.vault_exact
    refine ⟨rfl, ?_, rfl⟩
    simp only [apply, step, Option.getD_some]
    omega

/-! ### What the desk shows -/

/-- Lamports of real SOL a buy of `lamportsIn` adds, and the tokens it gets, from a state. -/
def quoteBuy (l : Launch) (s : State) (lamportsIn : Nat) : Nat × Nat :=
  let net := lamportsIn - feeOf lamportsIn l.feeBps
  (net, buyOut s net)

/-- How far a state is to graduation, in basis points, capped at 10000. -/
def progressBps (l : Launch) (s : State) : Nat :=
  if l.graduationSol = 0 then 10000 else min 10000 (s.realSol * 10000 / l.graduationSol)

theorem progressBps_le (l : Launch) (s : State) : progressBps l s ≤ 10000 := by
  unfold progressBps
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- The price a first buyer pays, in lamports per million raw units. -/
def openPricePerMillion (l : Launch) : Nat := l.virtualSol * 1000000 / l.virtualTokens

/-- The price of a state's reserves, in lamports per million raw units. -/
def pricePerMillion (s : State) : Nat := if s.vTok = 0 then 0 else s.vSol * 1000000 / s.vTok

def validChecks (l : Launch) : List Bool :=
  [decide (l.decimals ≤ 9), decide (0 < l.virtualSol), decide (0 < l.curveSupply),
   decide (l.curveSupply < l.virtualTokens), decide (l.virtualTokens ≤ u64Max), decide (l.feeBps ≤ maxFeeBps),
   decide (0 < l.graduationSol), decide (l.virtualSol + l.graduationSol ≤ u64Max),
   decide (l.graduationSol * (l.virtualTokens - l.curveSupply) ≤ l.virtualSol * l.curveSupply),
   decide (l.virtualTokens ≤ l.curveSupply + l.poolReserve), decide (l.curveSupply + l.poolReserve ≤ u64Max),
   decide (l.virtualSol ≤ l.graduationSol * (l.virtualTokens - l.curveSupply - 1))]

/-- The checks shown one by one are exactly `Valid`. -/
theorem validChecks_iff (l : Launch) : (validChecks l).all id = true ↔ l.Valid := by
  simp [validChecks, Launch.Valid, and_assoc]

/-- Buy `lamports` again and again, at most `fuel` times, until the curve graduates or a buy fails. -/
def fillToGraduation (l : Launch) (lamports : Nat) : Nat → State → Nat → State × Nat
  | 0, s, n => (s, n)
  | fuel + 1, s, n =>
    match step l s (.buy lamports 0) with
    | none => (s, n)
    | some s' => if s'.complete then (s', n + 1) else fillToGraduation l lamports fuel s' (n + 1)

/-- Filling the curve is a run of buys, so every promise holds of where it ends. -/
theorem fillToGraduation_reachable (l : Launch) (lamports fuel : Nat) (s : State) (n : Nat) :
    ∃ actions, run l s actions = (fillToGraduation l lamports fuel s n).1 := by
  induction fuel generalizing s n with
  | zero => exact ⟨[], rfl⟩
  | succ fuel ih =>
    unfold fillToGraduation
    cases h : step l s (.buy lamports 0) with
    | none => exact ⟨[], rfl⟩
    | some s' =>
      simp only
      split
      · exact ⟨[.buy lamports 0], by simp [run, apply, h]⟩
      · obtain ⟨as, has⟩ := ih s' (n + 1)
        exact ⟨.buy lamports 0 :: as, by simp [run, apply, h, has]⟩

theorem run_append (l : Launch) (s : State) (as bs : List Action) :
    run l s (as ++ bs) = run l (run l s as) bs := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => exact ih _

/-- Fill the curve with equal buys, then migrate it: the pool the launch would open. -/
def fillAndMigrate (l : Launch) (lamports : Nat) : State × Nat :=
  let (s, n) := fillToGraduation l lamports 100000 (start l) 0
  (apply l s .migrate, n)

theorem fillAndMigrate_reachable (l : Launch) (lamports : Nat) :
    ∃ actions, run l (start l) actions = (fillAndMigrate l lamports).1 := by
  obtain ⟨as, has⟩ := fillToGraduation_reachable l lamports 100000 (start l) 0
  refine ⟨as ++ [.migrate], ?_⟩
  unfold fillAndMigrate
  simp [run_append, has, run]

end Bound.Launch
