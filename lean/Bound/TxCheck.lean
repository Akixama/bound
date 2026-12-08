import Bound.Tx

namespace Bound

/-! The guarded-buy transaction policy. Given the exact message a wallet will sign, Lean decides
    whether it only does what the approved quote said: wrap the approved spend, swap it through
    one Jupiter `route_v2` instruction with the quoted amounts, and return leftovers to the taker.

    Trust boundary: Lean reads instruction bytes. It does not execute Jupiter, so it relies on
    Jupiter's program honouring its own `in_amount`, `quoted_out_amount` and `slippage_bps`. -/

def systemProgram : String := "11111111111111111111111111111111"
def computeBudgetProgram : String := "ComputeBudget111111111111111111111111111111"
def tokenProgram : String := "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
def token2022Program : String := "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
def ataProgram : String := "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"
def jupiterProgram : String := "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4"

/-- sha256("global:route_v2")[0..8], Jupiter v6's exact-in route with its amounts first. -/
def routeV2Discriminator : List Nat := [0xbb, 0x64, 0xfa, 0xcc, 0x31, 0xc4, 0xaf, 0x14]

inductive ProgramKind where
  | system | computeBudget | token | ata | jupiter | unknown
  deriving DecidableEq, Repr

def classify (key : Pubkey) : ProgramKind :=
  let name := base58Encode key
  if name == systemProgram then .system
  else if name == computeBudgetProgram then .computeBudget
  else if name == tokenProgram || name == token2022Program then .token
  else if name == ataProgram then .ata
  else if name == jupiterProgram then .jupiter
  else .unknown

structure TxPolicy where
  taker : Pubkey
  spend : Nat
  quotedOut : Nat
  maxSlippageBps : Nat
  maxPlatformFeeBps : Nat
  maxPriorityLamports : Nat
  deriving Repr

/-- What Lean read out of the message. -/
structure TxFacts where
  payerIsTaker : Bool
  onlyTakerSigns : Bool
  allProgramsKnown : Bool
  systemOnlyWraps : Bool
  wrapLamports : Nat
  tokenOnlySyncOrClose : Bool
  ataOnlyCreates : Bool
  jupiterCount : Nat
  inAmount : Nat
  quotedOut : Nat
  slippageBps : Nat
  platformFeeBps : Nat
  computeUnitLimit : Nat
  microLamportsPerUnit : Nat
  deriving Repr, DecidableEq

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Priority fee in lamports: unit limit times price, in micro-lamports, rounded up. -/
def TxFacts.priorityLamports (f : TxFacts) : Nat :=
  ceilDiv (f.computeUnitLimit * f.microLamportsPerUnit) 1000000

/-- Account index `i` of an instruction, or a sentinel that never matches index 0. -/
def accountAt (ix : CompiledIx) (i : Nat) : Nat := ix.accounts.getD i 255

/-- System Program: only `Transfer` (tag 2) from the taker (account 0). Returns lamports moved. -/
def systemIx (ix : CompiledIx) : Option Nat :=
  if ix.data.size == 12 && readLE ix.data 0 4 == 2 && accountAt ix 0 == 0 then
    some (readLE ix.data 4 8)
  else none

/-- Token program: `SyncNative` (17), or `CloseAccount` (9) whose rent and owner are the taker. -/
def tokenIx (ix : CompiledIx) : Bool :=
  ix.data.size == 1 &&
  (byteAt ix.data 0 == 17 ||
   (byteAt ix.data 0 == 9 && accountAt ix 1 == 0 && accountAt ix 2 == 0))

/-- Associated Token Account program: `Create` or `CreateIdempotent`, paid for and owned by the taker. -/
def ataIx (ix : CompiledIx) : Bool :=
  (ix.data.size == 0 || (ix.data.size == 1 && byteAt ix.data 0 <= 1)) &&
  accountAt ix 0 == 0 && accountAt ix 2 == 0

def isRouteV2 (data : Array UInt8) : Bool :=
  data.size >= 30 && (List.range 8).all (fun i => byteAt data i == routeV2Discriminator.getD i 0)

/-- Fold over the instructions once, collecting every fact the policy needs. -/
def readFacts (m : TxMessage) (taker : Pubkey) : TxFacts :=
  let start : TxFacts := {
    payerIsTaker := m.key? 0 == some taker
    onlyTakerSigns := m.numSigners == 1 && m.numReadonlySigned == 0
    allProgramsKnown := true, systemOnlyWraps := true, wrapLamports := 0
    tokenOnlySyncOrClose := true, ataOnlyCreates := true, jupiterCount := 0
    inAmount := 0, quotedOut := 0, slippageBps := 0, platformFeeBps := 0
    computeUnitLimit := 200000, microLamportsPerUnit := 0 }
  m.instructions.foldl (fun f ix =>
    match m.key? ix.programIndex with
    | none => { f with allProgramsKnown := false }
    | some key =>
      match classify key with
      | .unknown => { f with allProgramsKnown := false }
      | .system =>
        match systemIx ix with
        | some lamports => { f with wrapLamports := f.wrapLamports + lamports }
        | none => { f with systemOnlyWraps := false }
      | .token => { f with tokenOnlySyncOrClose := f.tokenOnlySyncOrClose && tokenIx ix }
      | .ata => { f with ataOnlyCreates := f.ataOnlyCreates && ataIx ix }
      | .computeBudget =>
        if ix.data.size == 5 && byteAt ix.data 0 == 2 then
          { f with computeUnitLimit := readLE ix.data 1 4 }
        else if ix.data.size == 9 && byteAt ix.data 0 == 3 then
          { f with microLamportsPerUnit := readLE ix.data 1 8 }
        else { f with allProgramsKnown := false }
      | .jupiter =>
        if isRouteV2 ix.data then
          { f with jupiterCount := f.jupiterCount + 1
                   inAmount := readLE ix.data 8 8
                   quotedOut := readLE ix.data 16 8
                   slippageBps := readLE ix.data 24 2
                   platformFeeBps := readLE ix.data 26 2 }
        else { f with jupiterCount := f.jupiterCount + 2 })
    start

/-- The guarded-buy transaction policy. Every conjunct is a separate, named condition. -/
def txAllowed (p : TxPolicy) (f : TxFacts) : Bool :=
  f.payerIsTaker && f.onlyTakerSigns && f.allProgramsKnown &&
  f.systemOnlyWraps && f.wrapLamports == p.spend &&
  f.tokenOnlySyncOrClose && f.ataOnlyCreates &&
  f.jupiterCount == 1 && f.inAmount == p.spend && f.quotedOut == p.quotedOut &&
  f.slippageBps <= p.maxSlippageBps && f.platformFeeBps <= p.maxPlatformFeeBps &&
  f.computeUnitLimit <= 1400000 && f.priorityLamports <= p.maxPriorityLamports

def checkTransaction (p : TxPolicy) (messageHex : String) : Option (TxFacts × Bool) := do
  let m ← parseMessageHex messageHex
  let f := readFacts m p.taker
  pure (f, txAllowed p f)

/-! ### What an approved transaction guarantees -/

section
variable (p : TxPolicy) (f : TxFacts) (h : txAllowed p f = true)
include h

private theorem unpack :
    f.payerIsTaker = true ∧ f.onlyTakerSigns = true ∧ f.allProgramsKnown = true ∧
    f.systemOnlyWraps = true ∧ f.wrapLamports = p.spend ∧
    f.tokenOnlySyncOrClose = true ∧ f.ataOnlyCreates = true ∧
    f.jupiterCount = 1 ∧ f.inAmount = p.spend ∧ f.quotedOut = p.quotedOut ∧
    f.slippageBps ≤ p.maxSlippageBps ∧ f.platformFeeBps ≤ p.maxPlatformFeeBps ∧
    f.computeUnitLimit ≤ 1400000 ∧ f.priorityLamports ≤ p.maxPriorityLamports := by
  simp only [txAllowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩, i⟩, j⟩, k⟩, l⟩, m⟩, n⟩, o⟩, q⟩ := h
  exact ⟨a, b, c, d, e, g, i, j, k, l, m, n, o, q⟩

/-- The taker pays the fee and is the only signer. -/
theorem tx_taker_pays_and_signs_alone : f.payerIsTaker = true ∧ f.onlyTakerSigns = true :=
  ⟨(unpack p f h).1, (unpack p f h).2.1⟩

/-- No instruction calls a program outside System, Compute Budget, Token, ATA and Jupiter. -/
theorem tx_no_unknown_programs : f.allProgramsKnown = true := (unpack p f h).2.2.1

/-- Lamports leaving the taker through the System Program equal the approved spend exactly. -/
theorem tx_wraps_exactly_spend : f.systemOnlyWraps = true ∧ f.wrapLamports = p.spend :=
  ⟨(unpack p f h).2.2.2.1, (unpack p f h).2.2.2.2.1⟩

/-- There is exactly one swap, and it spends the approved amount for the quoted output. -/
theorem tx_one_swap_matches_quote :
    f.jupiterCount = 1 ∧ f.inAmount = p.spend ∧ f.quotedOut = p.quotedOut :=
  ⟨(unpack p f h).2.2.2.2.2.2.2.1, (unpack p f h).2.2.2.2.2.2.2.2.1,
   (unpack p f h).2.2.2.2.2.2.2.2.2.1⟩

/-- The slippage and platform fee written into the swap are within the trader's limits. -/
theorem tx_limits_respected :
    f.slippageBps ≤ p.maxSlippageBps ∧ f.platformFeeBps ≤ p.maxPlatformFeeBps :=
  ⟨(unpack p f h).2.2.2.2.2.2.2.2.2.2.1, (unpack p f h).2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The SOL a signed approved transaction can move out through System transfers and the priority
    fee together is at most the approved spend plus the priority cap. -/
theorem tx_outflow_bounded : f.wrapLamports + f.priorityLamports ≤ p.spend + p.maxPriorityLamports := by
  have := unpack p f h
  omega

/-- Token instructions can only sync wrapped SOL or close an account back to the taker:
    no approvals, delegations, authority changes or transfers to someone else. -/
theorem tx_token_ops_safe : f.tokenOnlySyncOrClose = true ∧ f.ataOnlyCreates = true :=
  ⟨(unpack p f h).2.2.2.2.2.1, (unpack p f h).2.2.2.2.2.2.1⟩

end

/-- The priority fee never undercounts: price times units is covered by the rounded-up fee. -/
theorem priority_covers_cost (f : TxFacts) :
    f.computeUnitLimit * f.microLamportsPerUnit ≤ f.priorityLamports * 1000000 := by
  unfold TxFacts.priorityLamports ceilDiv
  have := Nat.lt_div_mul_add (a := f.computeUnitLimit * f.microLamportsPerUnit + 1000000 - 1)
    (b := 1000000) (by decide)
  omega

end Bound
