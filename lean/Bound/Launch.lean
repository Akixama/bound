/-
Bound · a launch: what a creator states, what must be true of it, and what follows.

  `Launch`    the numbers a creator states for a coin on the Bound curve
  `Valid`     what those numbers must satisfy; a yes or no Lean works out with `decide`
  `step`      one instruction of the on-chain program, as a function on the curve's state
  `run`       any list of instructions, in any order, failed ones changing nothing
  `Promises`  everything Bound promises about a coin launched from a valid launch
  `bound`     the one theorem: stated and valid, so every promise holds

A launch certificate is three lines on top of this file:

  def launch : Launch := { … }
  theorem stated : launch.Valid := by decide
  theorem proven : Promises launch := bound launch stated

The on-chain program in `onchain/BoundLaunch.lean` uses the same formulas on `UInt64` with checked
arithmetic. That the program follows this model is tested in LiteSVM, not proven.
-/
import Bound.Gate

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
  /-- The whole supply, minted once into the curve. Nothing can mint more. -/
  curveSupply : Nat
  /-- The fee on every trade, in basis points. -/
  feeBps : Nat
  /-- The real SOL at which the curve graduates and stops trading. -/
  graduationSol : Nat
  deriving Repr, DecidableEq

/-- Stated well. The last condition says the curve reaches its graduation target before the supply runs out:
selling the whole supply on the curve, without fees or rounding, raises `virtualSol * curveSupply / (virtualTokens - curveSupply)`. -/
def Launch.Valid (l : Launch) : Prop :=
  l.decimals ≤ 9 ∧ 0 < l.virtualSol ∧ 0 < l.curveSupply ∧ l.curveSupply < l.virtualTokens ∧
  l.virtualTokens ≤ u64Max ∧ l.feeBps ≤ maxFeeBps ∧ 0 < l.graduationSol ∧
  l.virtualSol + l.graduationSol ≤ u64Max ∧
  l.graduationSol * (l.virtualTokens - l.curveSupply) ≤ l.virtualSol * l.curveSupply

instance (l : Launch) : Decidable l.Valid := by
  unfold Launch.Valid
  infer_instance

/-- The curve account's numbers. `vault` is what the account holds above its rent. -/
structure State where
  vSol : Nat
  vTok : Nat
  realSol : Nat
  sold : Nat
  fees : Nat
  vault : Nat
  complete : Bool
  deriving Repr, DecidableEq

/-- The state right after the launch instruction. -/
def start (l : Launch) : State :=
  { vSol := l.virtualSol, vTok := l.virtualTokens, realSol := 0, sold := 0, fees := 0, vault := 0, complete := false }

/-- The instructions anyone can send after launch. -/
inductive Action where
  | buy (lamportsIn minTokensOut : Nat)
  | sell (tokensIn minLamportsOut : Nat)
  | claim
  deriving Repr, DecidableEq

/-- The fee on an amount, rounded down. -/
def feeOf (amount bps : Nat) : Nat := amount * bps / 10000

/-- Tokens out for `net` lamports in, rounded down. -/
def buyOut (s : State) (net : Nat) : Nat := net * s.vTok / (s.vSol + net)

/-- Lamports out, before the fee, for `t` tokens in, rounded down. -/
def sellGross (s : State) (t : Nat) : Nat := t * s.vSol / (s.vTok + t)

/-- One instruction. `none` is a failed transaction. -/
def step (l : Launch) (s : State) : Action → Option State
  | .buy lamportsIn minOut =>
    let fee := feeOf lamportsIn l.feeBps
    let net := lamportsIn - fee
    let out := buyOut s net
    if s.complete = false ∧ 0 < lamportsIn ∧ 0 < out ∧ minOut ≤ out ∧ s.sold + out ≤ l.curveSupply then
      some { s with
        vSol := s.vSol + net, vTok := s.vTok - out, realSol := s.realSol + net, sold := s.sold + out,
        fees := s.fees + fee, vault := s.vault + lamportsIn,
        complete := decide (l.graduationSol ≤ s.realSol + net) }
    else none
  | .sell t minOut =>
    let gross := sellGross s t
    let fee := feeOf gross l.feeBps
    let net := gross - fee
    if s.complete = false ∧ 0 < t ∧ t ≤ s.sold ∧ gross ≤ s.realSol ∧ 0 < net ∧ minOut ≤ net then
      some { s with
        vSol := s.vSol - gross, vTok := s.vTok + t, realSol := s.realSol - gross, sold := s.sold - t,
        fees := s.fees + fee, vault := s.vault - net }
    else none
  | .claim => some { s with fees := 0, vault := s.vault - s.fees }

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

/-- Bound's strictest rules for a mint. -/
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

theorem buyOut_le (s : State) (net : Nat) : buyOut s net ≤ s.vTok := by
  unfold buyOut
  apply Nat.div_le_of_le_mul
  have : net * s.vTok ≤ (s.vSol + net) * s.vTok := Nat.mul_le_mul_right _ (by omega)
  exact this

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

/-! ### The invariant every reachable state keeps -/

/-- What stays true of the curve, whatever is traded. -/
structure Inv (l : Launch) (s : State) : Prop where
  vsol_tracks : s.vSol = l.virtualSol + s.realSol
  vtok_tracks : s.vTok + s.sold = l.virtualTokens
  sold_capped : s.sold ≤ l.curveSupply
  vault_exact : s.vault = s.realSol + s.fees
  k_floor : l.virtualSol * l.virtualTokens ≤ s.vSol * s.vTok

theorem inv_start (l : Launch) : Inv l (start l) :=
  { vsol_tracks := by simp [start]
    vtok_tracks := by simp [start]
    sold_capped := by simp [start]
    vault_exact := by simp [start]
    k_floor := by simp [start] }

theorem inv_step (l : Launch) (hv : l.Valid) (s s' : State) (a : Action)
    (hs : Inv l s) (h : step l s a = some s') : Inv l s' := by
  have hfee : l.feeBps ≤ 10000 := by unfold Launch.Valid maxFeeBps at hv; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  cases a with
  | buy lamportsIn minOut =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨_, _, _, _, hcap⟩ := hc
      injection h with h
      subst h
      have hf := feeOf_le lamportsIn l.feeBps hfee
      have ho := buyOut_le s (lamportsIn - feeOf lamportsIn l.feeBps)
      have hk := buy_keeps_k s (lamportsIn - feeOf lamportsIn l.feeBps)
      exact
        { vsol_tracks := by simp only; omega
          vtok_tracks := by simp only; omega
          sold_capped := by simp only; omega
          vault_exact := by simp only; omega
          k_floor := by simp only; exact Nat.le_trans h5 hk }
    · contradiction
  | sell t minOut =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨_, _, hts, hgr, _, _⟩ := hc
      injection h with h
      subst h
      have hf := feeOf_le (sellGross s t) l.feeBps hfee
      have hk := sell_keeps_k s t
      exact
        { vsol_tracks := by simp only; omega
          vtok_tracks := by simp only; omega
          sold_capped := by simp only; omega
          vault_exact := by simp only; omega
          k_floor := by simp only; exact Nat.le_trans h5 hk }
    · contradiction
  | claim =>
    simp only [step] at h
    injection h with h
    subst h
    exact
      { vsol_tracks := h1
        vtok_tracks := h2
        sold_capped := h3
        vault_exact := by simp only; omega
        k_floor := h5 }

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

/-! ### Graduation -/

theorem no_buy_after_graduation (l : Launch) (s : State) (lamportsIn minOut : Nat)
    (hc : s.complete = true) : step l s (.buy lamportsIn minOut) = none := by
  simp [step, hc]

theorem no_sell_after_graduation (l : Launch) (s : State) (t minOut : Nat)
    (hc : s.complete = true) : step l s (.sell t minOut) = none := by
  simp [step, hc]

theorem apply_keeps_complete (l : Launch) (s : State) (a : Action) (hc : s.complete = true) :
    (apply l s a).complete = true := by
  cases a with
  | buy x y => simp [apply, no_buy_after_graduation l s x y hc, hc]
  | sell x y => simp [apply, no_sell_after_graduation l s x y hc, hc]
  | claim => simp [apply, step, hc]

theorem graduation_is_final (l : Launch) (s : State) (hc : s.complete = true) (actions : List Action) :
    (run l s actions).complete = true := by
  induction actions generalizing s with
  | nil => simpa [run] using hc
  | cons a as ih => exact ih (apply l s a) (apply_keeps_complete l s a hc)

/-! ### Single trades -/

theorem buy_respects_min (l : Launch) (s s' : State) (lamportsIn minOut : Nat)
    (h : step l s (.buy lamportsIn minOut) = some s') :
    minOut ≤ s'.sold - s.sold ∧ s'.vault = s.vault + lamportsIn := by
  simp only [step] at h
  split at h
  · rename_i hc
    obtain ⟨_, _, _, hmin, _⟩ := hc
    injection h with h
    subst h
    exact ⟨by show minOut ≤ s.sold + _ - s.sold; omega, rfl⟩
  · contradiction

theorem sell_respects_min (l : Launch) (s s' : State) (t minOut : Nat)
    (hv : s.vault = s.realSol + s.fees)
    (h : step l s (.sell t minOut) = some s') :
    minOut ≤ s.vault - s'.vault ∧ s.vault - s'.vault ≤ s.realSol ∧ s'.sold + t = s.sold := by
  have hle : ∀ g f : Nat, g - f ≤ g := fun g f => Nat.sub_le g f
  simp only [step] at h
  split at h
  · rename_i hc
    obtain ⟨_, _, hts, hgr, hpos, hmin⟩ := hc
    injection h with h
    subst h
    have := hle (sellGross s t) (feeOf (sellGross s t) l.feeBps)
    refine ⟨?_, ?_, ?_⟩
    · show minOut ≤ s.vault - (s.vault - _); omega
    · show s.vault - (s.vault - _) ≤ s.realSol; omega
    · show s.sold - t + t = s.sold; omega
  · contradiction

/-! ### The promises -/

/-- Everything Bound promises about a coin launched from the definition `l`. -/
structure Promises (l : Launch) : Prop where
  /-- Vault · Whatever is traded, in whatever order, the curve holds every lamport of reserve and fees it owes. -/
  vault_always_covers : ∀ actions,
    (run l (start l) actions).vault = (run l (start l) actions).realSol + (run l (start l) actions).fees
  /-- Supply · No sequence of trades sells more than the supply minted into the curve. -/
  supply_is_fixed : ∀ actions, (run l (start l) actions).sold ≤ l.curveSupply
  /-- Curve · The product of the reserves never falls. -/
  k_never_falls : ∀ actions,
    l.virtualSol * l.virtualTokens ≤ (run l (start l) actions).vSol * (run l (start l) actions).vTok
  /-- Curve · The token reserve never runs dry. -/
  never_runs_dry : ∀ actions, 0 < (run l (start l) actions).vTok
  /-- Curve · The coin never trades below its opening price. -/
  never_below_open : ∀ actions,
    l.virtualSol * (run l (start l) actions).vTok ≤ (run l (start l) actions).vSol * l.virtualTokens
  /-- Graduation · A graduated curve takes no buy and no sell. -/
  locked_after_graduation : ∀ s : State, s.complete = true →
    (∀ x y, step l s (.buy x y) = none) ∧ (∀ x y, step l s (.sell x y) = none)
  /-- Graduation · Once graduated, always graduated. -/
  graduation_is_final : ∀ s : State, s.complete = true → ∀ actions, (run l s actions).complete = true
  /-- Trades · A buy delivers at least the tokens asked for, and the curve keeps every lamport paid. -/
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
  /-- Mint · The mint a launch leaves passes Bound's own strictest authority rules. -/
  passes_bound_gate : authorityGate strictest launchMint = true

/-- Stated and valid, so every promise holds. -/
theorem bound (l : Launch) (h : l.Valid) : Promises l := by
  have hv := h
  unfold Launch.Valid maxFeeBps at h
  obtain ⟨_, hvs, _, hcs, _, hfee, _, _, _⟩ := h
  refine
    { vault_always_covers := fun actions => (inv_reachable l hv actions).vault_exact
      supply_is_fixed := fun actions => (inv_reachable l hv actions).sold_capped
      k_never_falls := fun actions => (inv_reachable l hv actions).k_floor
      never_runs_dry := ?_
      never_below_open := ?_
      locked_after_graduation := fun s hc =>
        ⟨fun x y => no_buy_after_graduation l s x y hc, fun x y => no_sell_after_graduation l s x y hc⟩
      graduation_is_final := fun s hc actions => graduation_is_final l s hc actions
      buyer_gets_min := fun s s' x y hs => buy_respects_min l s s' x y hs
      seller_gets_min := fun actions s' t y hs =>
        sell_respects_min l _ s' t y (inv_reachable l hv actions).vault_exact hs
      fee_is_capped := fun amount => feeOf_capped amount l.feeBps hfee
      claim_takes_only_fees := ?_
      passes_bound_gate := rfl }
  · intro actions
    have hi := inv_reachable l hv actions
    have := hi.vtok_tracks
    have := hi.sold_capped
    omega
  · intro actions
    have hi := inv_reachable l hv actions
    have ht : (run l (start l) actions).vTok ≤ l.virtualTokens := by have := hi.vtok_tracks; omega
    have hs : l.virtualSol ≤ (run l (start l) actions).vSol := by have := hi.vsol_tracks; omega
    calc l.virtualSol * (run l (start l) actions).vTok
        ≤ (run l (start l) actions).vSol * (run l (start l) actions).vTok := Nat.mul_le_mul_right _ hs
      _ ≤ (run l (start l) actions).vSol * l.virtualTokens := Nat.mul_le_mul_left _ ht
  · intro actions
    have hi := inv_reachable l hv actions
    have := hi.vault_exact
    refine ⟨rfl, ?_, rfl⟩
    simp only [apply, step, Option.getD_some]
    omega

/-! ### What a launch looks like on the curve -/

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

/-- The curve's numbers as they open: the price a first buyer pays, in lamports per million raw units. -/
def openPricePerMillion (l : Launch) : Nat := l.virtualSol * 1000000 / l.virtualTokens

/-- Each condition of `Valid`, in order, as a yes or no. -/
def validChecks (l : Launch) : List Bool :=
  [decide (l.decimals ≤ 9), decide (0 < l.virtualSol), decide (0 < l.curveSupply),
   decide (l.curveSupply < l.virtualTokens), decide (l.virtualTokens ≤ u64Max), decide (l.feeBps ≤ maxFeeBps),
   decide (0 < l.graduationSol), decide (l.virtualSol + l.graduationSol ≤ u64Max),
   decide (l.graduationSol * (l.virtualTokens - l.curveSupply) ≤ l.virtualSol * l.curveSupply)]

/-- The checks shown one by one are exactly `Valid`. -/
theorem validChecks_iff (l : Launch) : (validChecks l).all id = true ↔ l.Valid := by
  simp [validChecks, Launch.Valid]

/-- Buy `lamports` again and again, at most `fuel` times, until the curve graduates or a buy fails. -/
def fillToGraduation (l : Launch) (lamports : Nat) : Nat → State → Nat → State × Nat
  | 0, s, n => (s, n)
  | fuel + 1, s, n =>
    match step l s (.buy lamports 0) with
    | none => (s, n)
    | some s' => if s'.complete then (s', n + 1) else fillToGraduation l lamports fuel s' (n + 1)

/-- Filling the curve is a run of buys from the start, so every promise holds of where it ends. -/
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

end Bound.Launch
