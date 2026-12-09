/-
LeanPad · a perpetual market: what its parameters must satisfy, and what follows for every trader and LP.

  `Market`    the parameters of one market: leverage, maintenance margin, fee, profit cap, oracle band
  `Valid`     what those parameters must satisfy; a yes or no Lean works out with `decide`
  `step`      one instruction, as a function on the market's state
  `run`       any list of instructions, in any order, failed ones changing nothing
  `Promises`  everything LeanPad promises about a market with valid parameters
  `bound`     the one theorem: valid, so every promise holds

An LP pool is the other side of every position. A position opens at the oracle price with some
collateral, at no more than the market's leverage, and the pool sets aside its largest possible win,
`maxProfit` times the collateral. Opening is refused if the pool's free liquidity cannot cover that.
So whatever the price does, every open position could be closed at its largest win at once and the
pool would pay them all. A trader can lose at most the collateral, and a position can only be
liquidated when its value falls below the maintenance margin, for exactly what a close would pay.

Holding a position costs a borrow fee: a share of its notional at entry for every hour it is open,
at most 0.1%. It comes off what the position is worth and stays in the pool, so it goes to the LPs.

Prices come from Pyth's price accounts on Solana, decoded here. A trade needs a price that is positive,
fully verified, fresh and known to within the market's confidence band.

Units: prices are micro-dollars per whole token (SOL at $59.58 is 59580000), sizes are base units
with 9 decimals, and collateral, liquidity and fees are micro-dollars (USDC's 6 decimals).
-/
import Bound.Crypto

namespace Bound.Perp

/-- Base units in one whole token. -/
def unit : Nat := 1000000000

/-- The most a trade pays in fees: 1%. -/
def maxFeeBps : Nat := 100

/-- The highest borrow fee a market may charge: 0.1% of a position's notional an hour. -/
def maxBorrowBps : Nat := 10

/-- Basis points in one, times seconds in an hour: the borrow fee's denominator. -/
def borrowScale : Nat := 36000000

structure Market where
  /-- The most a position's notional may be, as a multiple of its collateral. -/
  maxLeverage : Nat
  /-- Below this share of its notional, in basis points, a position's value can be liquidated. -/
  maintenanceBps : Nat
  /-- The fee to open and to close, on the notional, in basis points. -/
  feeBps : Nat
  /-- The most a position can win, as a multiple of its collateral. The pool reserves it. -/
  maxProfit : Nat
  /-- The widest oracle confidence a trade accepts, in basis points of the price. -/
  maxConfBps : Nat
  /-- The oldest oracle price a trade accepts, in seconds. -/
  maxAgeSec : Nat
  /-- What holding a position costs, in basis points of its notional at entry an hour. -/
  borrowBps : Nat
  deriving Repr, DecidableEq

/-- Stated well. A fresh position must be healthy: the maintenance margin at full leverage stays
    under the collateral, `maintenanceBps × maxLeverage < 100%`. -/
def Market.Valid (m : Market) : Prop :=
  1 ≤ m.maxLeverage ∧ m.maxLeverage ≤ 100 ∧ m.feeBps ≤ maxFeeBps ∧ 0 < m.maintenanceBps ∧
  m.maintenanceBps * m.maxLeverage < 10000 ∧ 1 ≤ m.maxProfit ∧ m.maxProfit ≤ 100 ∧ m.maxConfBps ≤ 1000 ∧
  0 < m.maxAgeSec ∧ m.maxAgeSec ≤ 300 ∧ m.borrowBps ≤ maxBorrowBps

instance (m : Market) : Decidable m.Valid := by
  unfold Market.Valid
  infer_instance

/-- A price, how far it may be off and how old it is, as an oracle reports them, and the clock. -/
structure Oracle where
  price : Nat
  conf : Nat
  age : Nat
  /-- The time of the trade, in seconds: the chain's clock. -/
  now : Nat
  deriving Repr, DecidableEq

/-- A price the market trades at: positive, known to within `maxConfBps` and at most `maxAgeSec` old. -/
def Oracle.ok (m : Market) (o : Oracle) : Bool :=
  0 < o.price && o.conf * 10000 ≤ o.price * m.maxConfBps && o.age ≤ m.maxAgeSec

/-- The dollar value of `size` base units at `price`. -/
def notional (size price : Nat) : Nat := size * price / unit

structure Position where
  long : Bool
  size : Nat
  entry : Nat
  collateral : Nat
  /-- The largest win the pool set aside for this position. -/
  reserve : Nat
  /-- When it opened, in seconds. -/
  openedAt : Nat
  deriving Repr, DecidableEq

/-- What the position has won at `price`; zero when it has lost. -/
def Position.gain (q : Position) (price : Nat) : Nat :=
  if q.long then notional q.size price - notional q.size q.entry else notional q.size q.entry - notional q.size price

/-- What the position has lost at `price`; zero when it has won. -/
def Position.loss (q : Position) (price : Nat) : Nat :=
  if q.long then notional q.size q.entry - notional q.size price else notional q.size price - notional q.size q.entry

/-- What the position is worth at `price`: its collateral, plus its win up to the cap, less its loss,
    and never below zero. -/
def Position.value (q : Position) (price : Nat) : Nat := q.collateral + min (q.gain price) q.reserve - q.loss price

def Position.closeFee (m : Market) (q : Position) (price : Nat) : Nat := notional q.size price * m.feeBps / 10000

/-- The borrow fee the position owes at `now`: its notional at entry, times the rate, times the hours open. -/
def Position.borrow (m : Market) (q : Position) (now : Nat) : Nat :=
  notional q.size q.entry * m.borrowBps * (now - q.openedAt) / borrowScale

/-- What the position is worth at `price` and `now`: its value less the borrow fee, never below zero. -/
def Position.worth (m : Market) (q : Position) (price now : Nat) : Nat := q.value price - q.borrow m now

/-- Below the maintenance margin. -/
def Position.liquidatable (m : Market) (q : Position) (price now : Nat) : Bool :=
  q.worth m price now * 10000 < notional q.size price * m.maintenanceBps

/-- What closing pays the trader: what it is worth, less the fee, which never takes more than that. -/
def payout (m : Market) (q : Position) (price now : Nat) : Nat :=
  q.worth m price now - min (q.closeFee m price) (q.worth m price now)

def openFee (m : Market) (size price : Nat) : Nat := notional size price * m.feeBps / 10000

/-- The position `collateral` dollars open at `now`: the fee comes off the collateral. -/
def opened (m : Market) (long : Bool) (size collateral price now : Nat) : Position :=
  let col := collateral - openFee m size price
  { long, size, entry := price, collateral := col, reserve := m.maxProfit * col, openedAt := now }

/-- The market's numbers. `pool` is the LPs' liquidity, `shares` the LP shares against it,
    `vault` everything the program holds. -/
structure State where
  vault : Nat
  pool : Nat
  shares : Nat
  fees : Nat
  positions : List Position
  deriving Repr, DecidableEq

def start : State := { vault := 0, pool := 0, shares := 0, fees := 0, positions := [] }

def collateralOf (ps : List Position) : Nat := (ps.map (·.collateral)).sum
def reservedOf (ps : List Position) : Nat := (ps.map (·.reserve)).sum

/-- Take the `i`-th position out of the book. -/
def pick : List Position → Nat → Option (Position × List Position)
  | [], _ => none
  | q :: rest, 0 => some (q, rest)
  | q :: rest, n + 1 => (pick rest n).map fun pr => (pr.1, q :: pr.2)

/-- Close `q`, already taken out of the book, at `price` and `now`. The pool takes the collateral and pays
    what the position is worth, so it keeps the borrow fee. -/
def settle (m : Market) (s : State) (q : Position) (rest : List Position) (price now : Nat) : State :=
  { s with vault := s.vault - payout m q price now, pool := s.pool + q.collateral - q.worth m price now,
           fees := s.fees + min (q.closeFee m price) (q.worth m price now), positions := rest }

/-- The shares a deposit of `a` mints: the deposit's part of the pool, rounded down. -/
def minted (s : State) (a : Nat) : Nat := if s.shares = 0 then a else a * s.shares / s.pool

/-- The instructions anyone can send. -/
inductive Action where
  /-- An LP adds liquidity and gets shares. -/
  | deposit (amount : Nat)
  /-- An LP burns shares for their part of the pool. -/
  | withdraw (shares : Nat)
  /-- A trader opens a position with `collateral` dollars. -/
  | openPosition (long : Bool) (size collateral : Nat) (oracle : Oracle)
  /-- The owner closes the `index`-th position. -/
  | close (index : Nat) (oracle : Oracle)
  /-- Anyone liquidates the `index`-th position, if it is below the maintenance margin. -/
  | liquidate (index : Nat) (oracle : Oracle)
  /-- The fees are paid out. -/
  | claim
  deriving Repr, DecidableEq

def step (m : Market) (s : State) : Action → Option State
  | .deposit a =>
    if 0 < a ∧ (s.shares = 0 ∨ 0 < s.pool) ∧ 0 < minted s a then
      some { s with vault := s.vault + a, pool := s.pool + a, shares := s.shares + minted s a }
    else none
  | .withdraw sh =>
    let amount := sh * s.pool / s.shares
    if 0 < sh ∧ sh ≤ s.shares ∧ reservedOf s.positions + amount ≤ s.pool then
      some { s with vault := s.vault - amount, pool := s.pool - amount, shares := s.shares - sh }
    else none
  | .openPosition long size c o =>
    if o.ok m = true ∧ 0 < notional size o.price ∧ openFee m size o.price < c ∧
        notional size o.price ≤ m.maxLeverage * (opened m long size c o.price o.now).collateral ∧
        reservedOf s.positions + (opened m long size c o.price o.now).reserve ≤ s.pool then
      some { s with vault := s.vault + c, fees := s.fees + openFee m size o.price,
                    positions := s.positions ++ [opened m long size c o.price o.now] }
    else none
  | .close i o =>
    match pick s.positions i with
    | some (q, rest) => if o.ok m = true then some (settle m s q rest o.price o.now) else none
    | none => none
  | .liquidate i o =>
    match pick s.positions i with
    | some (q, rest) =>
      if o.ok m = true ∧ q.liquidatable m o.price o.now = true then some (settle m s q rest o.price o.now) else none
    | none => none
  | .claim => if 0 < s.fees then some { s with vault := s.vault - s.fees, fees := 0 } else none

/-- A failed transaction changes nothing. -/
def apply (m : Market) (s : State) (a : Action) : State := (step m s a).getD s

/-- Any instructions, in any order. -/
def run (m : Market) (s : State) : List Action → State
  | [] => s
  | a :: as => run m (apply m s a) as

/-! ### Lemmas -/

theorem pick_spec {l : List Position} {i : Nat} {q : Position} {r : List Position}
    (h : pick l i = some (q, r)) :
    q ∈ l ∧ (∀ x ∈ r, x ∈ l) ∧ ∀ f : Position → Nat, (l.map f).sum = f q + (r.map f).sum := by
  induction l generalizing i r with
  | nil => simp [pick] at h
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [pick, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx, fun f => by simp⟩
    | succ n =>
      simp only [pick] at h
      cases hp : pick t n with
      | none => simp [hp] at h
      | some pr =>
        obtain ⟨p, r'⟩ := pr
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih hp
        refine ⟨List.mem_cons_of_mem _ h1, ?_, fun f => ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h2 x hx)
        · simp only [List.map_cons, List.sum_cons, h3 f]
          omega

theorem pick_some {l : List Position} {i : Nat} (h : i < l.length) : ∃ q r, pick l i = some (q, r) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => exact ⟨a, t, rfl⟩
    | succ n =>
      obtain ⟨q, r, hp⟩ := ih (by simp at h; omega)
      exact ⟨q, a :: r, by simp [pick, hp]⟩

theorem value_le (q : Position) (p : Nat) : q.value p ≤ q.collateral + q.reserve := by
  unfold Position.value
  have := Nat.min_le_right (q.gain p) q.reserve
  omega

theorem worth_le (m : Market) (q : Position) (p now : Nat) : q.worth m p now ≤ q.collateral + q.reserve := by
  have := value_le q p
  unfold Position.worth
  omega

theorem sums_append (ps : List Position) (q : Position) :
    collateralOf (ps ++ [q]) = collateralOf ps + q.collateral ∧ reservedOf (ps ++ [q]) = reservedOf ps + q.reserve := by
  simp [collateralOf, reservedOf, List.map_append, List.sum_append]

/-- What holds of every state the market can reach. -/
structure Inv (m : Market) (s : State) : Prop where
  vault_exact : s.vault = s.pool + s.fees + collateralOf s.positions
  reserved_le : reservedOf s.positions ≤ s.pool
  positions_ok : ∀ q ∈ s.positions,
    notional q.size q.entry ≤ m.maxLeverage * q.collateral ∧ q.reserve = m.maxProfit * q.collateral

theorem inv_start (m : Market) : Inv m start :=
  ⟨by simp [start, collateralOf], by simp [start, reservedOf], by simp [start]⟩

theorem settle_inv (m : Market) (s : State) (q : Position) (rest : List Position) (i price now : Nat)
    (hs : Inv m s) (hp : pick s.positions i = some (q, rest)) : Inv m (settle m s q rest price now) := by
  obtain ⟨_, hsub, hsum⟩ := pick_spec hp
  have hc := hsum (·.collateral)
  have hr := hsum (·.reserve)
  have hv := worth_le m q price now
  have hve := hs.vault_exact
  have hre := hs.reserved_le
  have hf := Nat.min_le_right (q.closeFee m price) (q.worth m price now)
  simp only [collateralOf, reservedOf] at hve hre
  refine ⟨?_, ?_, fun x hx => hs.positions_ok x (hsub x hx)⟩
  · show s.vault - payout m q price now = s.pool + q.collateral - q.worth m price now +
      (s.fees + min (q.closeFee m price) (q.worth m price now)) + collateralOf rest
    unfold payout collateralOf
    omega
  · show reservedOf rest ≤ s.pool + q.collateral - q.worth m price now
    unfold reservedOf
    omega

theorem step_inv (m : Market) (s s' : State) (a : Action) (hs : Inv m s) (h : step m s a = some s') : Inv m s' := by
  have hve := hs.vault_exact
  have hre := hs.reserved_le
  cases a with
  | deposit a =>
    simp only [step] at h
    split at h
    · cases h
      exact ⟨by show s.vault + a = s.pool + a + s.fees + collateralOf s.positions; omega,
        by show reservedOf s.positions ≤ s.pool + a; omega, hs.positions_ok⟩
    · cases h
  | withdraw sh =>
    simp only [step] at h
    split at h
    · rename_i hc
      cases h
      generalize sh * s.pool / s.shares = X at hc ⊢
      exact ⟨by show s.vault - X = s.pool - X + s.fees + collateralOf s.positions; omega,
        by show reservedOf s.positions ≤ s.pool - X; omega, hs.positions_ok⟩
    · cases h
  | openPosition long size c o =>
    simp only [step] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨_, _, hfee, hlev, hres⟩ := hc
      obtain ⟨hca, hra⟩ := sums_append s.positions (opened m long size c o.price o.now)
      have hcol : (opened m long size c o.price o.now).collateral = c - openFee m size o.price := rfl
      refine ⟨?_, ?_, ?_⟩
      · show s.vault + c = s.pool + (s.fees + openFee m size o.price) +
          collateralOf (s.positions ++ [opened m long size c o.price o.now])
        rw [hca, hcol]
        omega
      · show reservedOf (s.positions ++ [opened m long size c o.price o.now]) ≤ s.pool
        rw [hra]
        exact hres
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hs.positions_ok x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨hlev, rfl⟩
    · cases h
  | close i o =>
    simp only [step] at h
    split at h
    · rename_i q rest hp
      split at h
      · cases h
        exact settle_inv m s q rest i o.price o.now hs hp
      · cases h
    · cases h
  | liquidate i o =>
    simp only [step] at h
    split at h
    · rename_i q rest hp
      split at h
      · cases h
        exact settle_inv m s q rest i o.price o.now hs hp
      · cases h
    · cases h
  | claim =>
    simp only [step] at h
    split at h
    · cases h
      exact ⟨by show s.vault - s.fees = s.pool + 0 + collateralOf s.positions; omega, hre, hs.positions_ok⟩
    · cases h

theorem apply_inv (m : Market) (s : State) (a : Action) (hs : Inv m s) : Inv m (apply m s a) := by
  unfold apply
  cases h : step m s a with
  | none => exact hs
  | some s' => exact step_inv m s s' a hs h

theorem run_inv (m : Market) (s : State) (actions : List Action) (hs : Inv m s) : Inv m (run m s actions) := by
  induction actions generalizing s with
  | nil => exact hs
  | cons a as ih => exact ih _ (apply_inv m s a hs)

theorem inv_reachable (m : Market) (actions : List Action) : Inv m (run m start actions) :=
  run_inv m start actions (inv_start m)

/-- A position opened at full leverage or less is not liquidatable at its own entry price. -/
theorem fresh_healthy (m : Market) (hv : m.Valid) (long : Bool) (size c price now : Nat)
    (hlev : notional size price ≤ m.maxLeverage * (opened m long size c price now).collateral) :
    (opened m long size c price now).liquidatable m price now = false := by
  have hval : (opened m long size c price now).worth m price now = (opened m long size c price now).collateral := by
    simp [Position.worth, Position.borrow, Position.value, Position.gain, Position.loss, opened]
  unfold Market.Valid at hv
  obtain ⟨_, _, _, _, hML, _⟩ := hv
  unfold Position.liquidatable
  rw [hval]
  have hsize : (opened m long size c price now).size = size := rfl
  rw [hsize]
  generalize (opened m long size c price now).collateral = C at hlev ⊢
  generalize notional size price = N at hlev ⊢
  simp only [decide_eq_false_iff_not, Nat.not_lt]
  calc N * m.maintenanceBps ≤ (m.maxLeverage * C) * m.maintenanceBps := Nat.mul_le_mul_right _ hlev
    _ = C * (m.maintenanceBps * m.maxLeverage) := by
        rw [Nat.mul_comm m.maxLeverage C, Nat.mul_assoc, Nat.mul_comm m.maxLeverage]
    _ ≤ C * 10000 := Nat.mul_le_mul_left _ (Nat.le_of_lt hML)

/-! ### The promises -/

/-- Everything LeanPad promises about a perpetual market with parameters `m`. -/
structure Promises (m : Market) : Prop where
  /-- Vault · Whatever is traded, in whatever order, the program holds every dollar of LP liquidity, trader collateral and fees it owes. -/
  vault_always_covers : ∀ actions,
    (run m start actions).vault = (run m start actions).pool + (run m start actions).fees + collateralOf (run m start actions).positions
  /-- Solvency · Whatever the price does, every open position could be closed at its largest win at once and the pool would pay them all. -/
  every_win_is_payable : ∀ actions, reservedOf (run m start actions).positions ≤ (run m start actions).pool
  /-- Leverage · No position is ever open above the market's leverage, and each one's win is reserved in full. -/
  leverage_capped : ∀ actions, ∀ q ∈ (run m start actions).positions,
    notional q.size q.entry ≤ m.maxLeverage * q.collateral ∧ q.reserve = m.maxProfit * q.collateral
  /-- Positions · A position just opened is never liquidatable at its entry price. -/
  fresh_position_is_healthy : ∀ s s' long size c o, step m s (.openPosition long size c o) = some s' →
    (opened m long size c o.price o.now).liquidatable m o.price o.now = false
  /-- Positions · Any open position can be closed at any good oracle price, and settling it never runs short. No one can trap it. -/
  close_always_succeeds : ∀ actions i o, o.ok m = true → i < (run m start actions).positions.length →
    ∃ q rest, pick (run m start actions).positions i = some (q, rest) ∧
      q.worth m o.price o.now ≤ (run m start actions).pool + q.collateral ∧
      step m (run m start actions) (.close i o) = some (settle m (run m start actions) q rest o.price o.now)
  /-- Positions · A close pays the trader the position's value less the borrow fee and a capped fee, and never charges them. -/
  close_pays_value : ∀ actions i o s', step m (run m start actions) (.close i o) = some s' →
    ∃ q rest, pick (run m start actions).positions i = some (q, rest) ∧ s'.positions = rest ∧
      (run m start actions).vault - s'.vault = payout m q o.price o.now ∧ s'.vault ≤ (run m start actions).vault
  /-- Positions · Below the cap, a win is paid in full; a loss never takes more than the collateral. -/
  wins_paid_in_full : ∀ (q : Position) p, q.gain p ≤ q.reserve →
    q.value p = q.collateral + q.gain p - q.loss p ∧ q.value p ≤ q.collateral + q.reserve
  /-- Liquidation · Only a position below the maintenance margin can be liquidated. -/
  healthy_positions_are_safe : ∀ s s' i o, step m s (.liquidate i o) = some s' →
    ∃ q rest, pick s.positions i = some (q, rest) ∧ q.liquidatable m o.price o.now = true
  /-- Liquidation · Anyone can liquidate a position below the maintenance margin, and it always succeeds. -/
  liquidation_always_possible : ∀ s q rest i o, pick s.positions i = some (q, rest) → o.ok m = true →
    q.liquidatable m o.price o.now = true → step m s (.liquidate i o) = some (settle m s q rest o.price o.now)
  /-- Liquidation · A liquidation pays the trader exactly what a close at the same price would. -/
  liquidation_pays_like_close : ∀ s s' i o, step m s (.liquidate i o) = some s' → step m s (.close i o) = some s'
  /-- Liquidity · An LP withdrawal never touches liquidity reserved for open positions. -/
  withdraw_keeps_reserve : ∀ s s' sh, step m s (.withdraw sh) = some s' → reservedOf s'.positions ≤ s'.pool
  /-- Liquidity · A deposit never mints shares worth more than it brings, so it never dilutes other LPs. -/
  deposit_never_dilutes : ∀ s s' a, 0 < s.shares → step m s (.deposit a) = some s' →
    (s'.shares - s.shares) * s.pool ≤ a * s.shares
  /-- Oracle · No position opens or closes at a price the oracle is unsure of. -/
  trades_need_good_oracle : ∀ s s' o,
    (∀ long size c, step m s (.openPosition long size c o) = some s' → o.ok m = true) ∧
    (∀ i, step m s (.close i o) = some s' → o.ok m = true)
  /-- Fees · A trade pays at most 1% in fees. -/
  fee_is_capped : ∀ n, n * m.feeBps / 10000 * 100 ≤ n
  /-- Fees · Holding a position costs at most 0.1% of its notional at entry an hour, and it stays with the LPs. -/
  borrow_is_capped : ∀ (q : Position) price now,
    q.borrow m now * borrowScale ≤ notional q.size q.entry * maxBorrowBps * (now - q.openedAt) ∧
    q.worth m price now = q.value price - q.borrow m now ∧
    ∀ s rest, q.borrow m now ≤ q.value price → q.value price ≤ s.pool + q.collateral →
      (settle m s q rest price now).pool = s.pool + q.collateral - q.value price + q.borrow m now
  /-- Fees · A claim pays exactly the fees, and leaves the pool and every position as they were. -/
  claim_takes_only_fees : ∀ actions s', step m (run m start actions) .claim = some s' →
    s'.pool = (run m start actions).pool ∧ s'.positions = (run m start actions).positions ∧
    (run m start actions).vault - s'.vault = (run m start actions).fees

/-- Valid, so every promise holds. -/
theorem bound (m : Market) (h : m.Valid) : Promises m := by
  have hv := h
  unfold Market.Valid maxFeeBps maxBorrowBps at h
  obtain ⟨_, _, hfee, _, _, _, _, _, _, _, hbor⟩ := h
  refine
    { vault_always_covers := fun actions => (inv_reachable m actions).vault_exact
      every_win_is_payable := fun actions => (inv_reachable m actions).reserved_le
      leverage_capped := fun actions => (inv_reachable m actions).positions_ok
      fresh_position_is_healthy := ?_
      close_always_succeeds := ?_
      close_pays_value := ?_
      wins_paid_in_full := ?_
      healthy_positions_are_safe := ?_
      liquidation_always_possible := ?_
      liquidation_pays_like_close := ?_
      withdraw_keeps_reserve := ?_
      deposit_never_dilutes := ?_
      trades_need_good_oracle := ?_
      fee_is_capped := ?_
      borrow_is_capped := ?_
      claim_takes_only_fees := ?_ }
  · intro s s' long size c o hs
    simp only [step] at hs
    split at hs
    · rename_i hc
      exact fresh_healthy m hv long size c o.price o.now hc.2.2.2.1
    · cases hs
  · intro actions i o ho hi
    obtain ⟨q, rest, hp⟩ := pick_some hi
    have inv := inv_reachable m actions
    obtain ⟨hq, _, hsum⟩ := pick_spec hp
    have hr := hsum (·.reserve)
    have hle := worth_le m q o.price o.now
    have hre := inv.reserved_le
    simp only [reservedOf] at hre
    refine ⟨q, rest, hp, by omega, ?_⟩
    simp [step, hp, ho]
  · intro actions i o s' hs
    have inv := inv_reachable m actions
    simp only [step] at hs
    split at hs
    · rename_i q rest hp
      split at hs
      · cases hs
        obtain ⟨_, _, hsum⟩ := pick_spec hp
        have hc := hsum (·.collateral)
        have hve := inv.vault_exact
        simp only [collateralOf] at hve
        have hpv : payout m q o.price o.now ≤ q.worth m o.price o.now := by unfold payout; omega
        have hv2 := worth_le m q o.price o.now
        have hre := inv.reserved_le
        have hr := hsum (·.reserve)
        simp only [reservedOf] at hre
        refine ⟨q, rest, hp, rfl, ?_, ?_⟩
        · show _ - (_ - payout m q o.price o.now) = _
          omega
        · show _ - payout m q o.price o.now ≤ _
          omega
      · cases hs
    · cases hs
  · intro q p hg
    refine ⟨?_, value_le q p⟩
    unfold Position.value
    rw [Nat.min_eq_left hg]
  · intro s s' i o hs
    simp only [step] at hs
    split at hs
    · rename_i q rest hp
      split at hs
      · rename_i hc
        exact ⟨q, rest, hp, hc.2⟩
      · cases hs
    · cases hs
  · intro s q rest i o hp ho hl
    simp [step, hp, ho, hl]
  · intro s s' i o hs
    simp only [step] at hs ⊢
    split at hs
    · rename_i q rest hp
      split at hs
      · rename_i hc
        rw [ite_eq_left hc.1]
        exact hs
      · cases hs
    · cases hs
  · intro s s' sh hs
    simp only [step] at hs
    split at hs
    · rename_i hc
      cases hs
      show reservedOf s.positions ≤ s.pool - sh * s.pool / s.shares
      omega
    · cases hs
  · intro s s' a hsh hs
    simp only [step] at hs
    split at hs
    · cases hs
      show (s.shares + minted s a - s.shares) * s.pool ≤ a * s.shares
      rw [Nat.add_sub_cancel_left, minted, ite_eq_right (Nat.pos_iff_ne_zero.mp hsh)]
      exact Nat.div_mul_le_self _ _
    · cases hs
  · intro s s' o
    refine ⟨fun long size c hs => ?_, fun i hs => ?_⟩
    · simp only [step] at hs
      split at hs
      · rename_i hc
        exact hc.1
      · cases hs
    · simp only [step] at hs
      split at hs
      · split at hs
        · rename_i ho
          exact ho
        · cases hs
      · cases hs
  · intro n
    have : n * m.feeBps / 10000 ≤ n * 100 / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hfee)
    have : n * 100 / 10000 * 100 ≤ n := by
      rw [show n * 100 / 10000 = n / 100 by omega]
      exact Nat.div_mul_le_self _ _
    calc n * m.feeBps / 10000 * 100 ≤ n * 100 / 10000 * 100 := Nat.mul_le_mul_right _ (by assumption)
      _ ≤ n := this
  · intro q price now
    refine ⟨?_, rfl, fun s rest h1 h2 => by
      show s.pool + q.collateral - (q.value price - q.borrow m now) = _
      omega⟩
    unfold Position.borrow
    calc notional q.size q.entry * m.borrowBps * (now - q.openedAt) / borrowScale * borrowScale
        ≤ notional q.size q.entry * m.borrowBps * (now - q.openedAt) := Nat.div_mul_le_self _ _
      _ ≤ notional q.size q.entry * 10 * (now - q.openedAt) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbor)
  · intro actions s' hs
    have inv := inv_reachable m actions
    simp only [step] at hs
    split at hs
    · cases hs
      have hve := inv.vault_exact
      exact ⟨rfl, rfl, by show _ - (_ - _) = _; omega⟩
    · cases hs

/-! ### Reading the market -/

/-- The conditions of `Valid`, one by one, for the page to show. -/
def validChecks (m : Market) : List Bool :=
  [decide (1 ≤ m.maxLeverage), decide (m.maxLeverage ≤ 100), decide (m.feeBps ≤ maxFeeBps), decide (0 < m.maintenanceBps),
   decide (m.maintenanceBps * m.maxLeverage < 10000), decide (1 ≤ m.maxProfit), decide (m.maxProfit ≤ 100),
   decide (m.maxConfBps ≤ 1000), decide (0 < m.maxAgeSec), decide (m.maxAgeSec ≤ 300), decide (m.borrowBps ≤ maxBorrowBps)]

/-- The checks shown one by one are exactly `Valid`. -/
theorem validChecks_iff (m : Market) : (validChecks m).all id = true ↔ m.Valid := by
  simp [validChecks, Market.Valid]

/-- The conditions an open must meet, one by one. -/
def openChecks (m : Market) (s : State) (long : Bool) (size c : Nat) (o : Oracle) : List Bool :=
  [o.ok m, decide (0 < notional size o.price), decide (openFee m size o.price < c),
   decide (notional size o.price ≤ m.maxLeverage * (opened m long size c o.price o.now).collateral),
   decide (reservedOf s.positions + (opened m long size c o.price o.now).reserve ≤ s.pool)]

/-- The checks shown one by one are exactly when `step` opens the position. -/
theorem openChecks_iff (m : Market) (s : State) (long : Bool) (size c : Nat) (o : Oracle) :
    (openChecks m s long size c o).all id = true ↔ (step m s (.openPosition long size c o)).isSome = true := by
  simp only [openChecks, step]
  split <;> simp_all

/-- The size, in base units, that `leverage` times `c` buys at `price`, after the fee comes off the collateral. -/
def sizeFor (m : Market) (c leverage price : Nat) : Nat :=
  leverage * c * 10000 / (10000 + leverage * m.feeBps) * unit / max price 1

/-! ### Reading Pyth -/

/-- The program that owns every verified Pyth price account on Solana. -/
def pythReceiver : String := "rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ"

/-- The program whose addresses hold the sponsored price feeds. -/
def pythPushOracle : String := "pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT"

/-- The account a feed's prices are pushed to: shard 0 of the push oracle, derived in Lean. -/
def feedAccount (feedHex : String) : Option Pubkey := do
  let feed ← hexBytes feedHex.toList
  let program ← base58Decode32 pythPushOracle
  (findProgramAddress [#[0, 0], feed] program).map (·.1)

/-- A two's-complement number of `bytes` bytes. -/
def signedLE (data : Array UInt8) (start bytes : Nat) : Int :=
  let n := readLE data start bytes
  if n < 2 ^ (8 * bytes - 1) then n else (n : Int) - 2 ^ (8 * bytes)

/-- A Pyth `PriceUpdateV2` account. -/
structure PythPrice where
  feedId : String
  /-- Verified by the full Wormhole guardian set, not a partial one. -/
  full : Bool
  price : Int
  conf : Nat
  expo : Int
  publishTime : Int
  deriving Repr

/-- The first 8 bytes of every `PriceUpdateV2` account: Anchor's `sha256("account:PriceUpdateV2")`, worked out here. -/
def pythDiscriminator : Array UInt8 := (sha256 "account:PriceUpdateV2".toUTF8.data).extract 0 8

#guard toHex pythDiscriminator == "22f123639d7ef4cd"

/-- Decode a `PriceUpdateV2`: discriminator, write authority, verification level, then the price message. -/
def decodePyth (d : Array UInt8) : Option PythPrice :=
  let tag := byteAt d 40
  let o := if tag == 0 then 42 else 41
  if d.extract 0 8 != pythDiscriminator ∨ tag > 1 ∨ d.size < o + 60 then none
  else some { feedId := toHex (d.extract o (o + 32)), full := tag == 1, price := signedLE d (o + 32) 8,
              conf := readLE d (o + 40) 8, expo := signedLE d (o + 48) 4, publishTime := signedLE d (o + 52) 8 }

/-- Pyth's units to micro-dollars, rounding down, or up for a confidence so it never looks tighter. -/
def toMicro (x : Nat) (expo : Int) (up : Bool) : Nat :=
  if 0 ≤ expo + 6 then x * 10 ^ (expo + 6).toNat
  else
    let d := 10 ^ (-(expo + 6)).toNat
    if up then (x + d - 1) / d else x / d

/-- The oracle a trade sees. An unverified or negative price becomes zero, which no market trades at. -/
def PythPrice.oracle (p : PythPrice) (now : Int) : Oracle :=
  { price := if p.full = true ∧ 0 < p.price then toMicro p.price.toNat p.expo false else 0,
    conf := toMicro p.conf p.expo true, age := (now - p.publishTime).toNat, now := now.toNat }

/-- A price only partly verified, or not positive, never opens or closes a position. -/
theorem unverified_never_trades (m : Market) (p : PythPrice) (now : Int) (h : p.full = false ∨ p.price ≤ 0) :
    (p.oracle now).ok m = false := by
  have : ¬(p.full = true ∧ 0 < p.price) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · simp [h] at h1
    · omega
  simp [PythPrice.oracle, Oracle.ok, this]

/-! ### Reading a position -/

/-- The highest price at which a long is liquidatable at `now`, or the lowest at which a short is, found
    by bisection on Lean's own `liquidatable`, so it agrees with the market to the micro-dollar. -/
def liquidationPrice (m : Market) (q : Position) (now : Nat := q.openedAt) : Nat :=
  let rec search (lo hi : Nat) : Nat → Nat
    | 0 => if q.long then lo else hi
    | fuel + 1 =>
      if hi ≤ lo + 1 then (if q.long then lo else hi) else
      let mid := (lo + hi) / 2
      -- A long is liquidatable below its price, a short above it.
      if q.long then (if q.liquidatable m mid now then search mid hi fuel else search lo mid fuel)
      else (if q.liquidatable m mid now then search lo mid fuel else search mid hi fuel)
  if q.long then search 0 q.entry 80 else search q.entry (q.entry * 4 + 1) 80

/-- The price at which the win reaches the cap: past it, the position gains nothing more. -/
def capPrice (q : Position) : Nat :=
  let reach := (q.reserve * unit + q.size - 1) / (max q.size 1)
  if q.long then q.entry + reach else q.entry - reach

end Bound.Perp
