import Bound.Gate

namespace Bound

/-- Integer-only limits. Lamports and output amounts use the token's smallest units. -/
structure TradeLimits where
  maxSpend : Nat
  maxSlippageBps : Nat
  maxFeeBps : Nat
  minLiquidityUsd : Nat
  deriving Repr, DecidableEq

structure TradeQuote where
  spend : Nat
  expectedOutput : Nat
  guaranteedOutput : Nat
  quotedFeeBps : Nat
  requestedSlippageBps : Nat
  reportedLiquidityUsd : Nat
  mintMatches : Bool
  takerMatches : Bool
  transactionPresent : Bool
  deriving Repr, DecidableEq

def spendAllowed (p : TradeLimits) (q : TradeQuote) : Bool :=
  0 < q.spend && q.spend <= p.maxSpend

def slippageAllowed (p : TradeLimits) (q : TradeQuote) : Bool :=
  q.requestedSlippageBps <= p.maxSlippageBps && q.requestedSlippageBps <= 10000

def feeAllowed (p : TradeLimits) (q : TradeQuote) : Bool :=
  q.quotedFeeBps <= p.maxFeeBps && q.quotedFeeBps <= 10000

def liquidityAllowed (p : TradeLimits) (q : TradeQuote) : Bool :=
  p.minLiquidityUsd <= q.reportedLiquidityUsd

/-- Conservative integer floor for the minimum output implied by the slippage cap. -/
def minimumOutput (q : TradeQuote) : Nat :=
  q.expectedOutput * (10000 - q.requestedSlippageBps) / 10000

def quoteAllowed (p : TradeLimits) (q : TradeQuote) : Bool :=
  spendAllowed p q && slippageAllowed p q && feeAllowed p q &&
  liquidityAllowed p q && q.mintMatches && q.takerMatches &&
  q.transactionPresent && (0 < minimumOutput q) &&
  minimumOutput q <= q.guaranteedOutput

/-- A live quote can be checked before a wallet is connected. This predicate makes no
    claim that the quote has a signable transaction. -/
def quoteWithinLimits (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote) : Bool :=
  authorityGate ap facts && spendAllowed p q && slippageAllowed p q &&
  feeAllowed p q && liquidityAllowed p q && q.mintMatches &&
  (0 < minimumOutput q) && (minimumOutput q <= q.guaranteedOutput)

def tradeAllowed (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote) : Bool :=
  authorityGate ap facts && quoteAllowed p q

theorem trade_pass_implies_authority (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) : authorityGate ap facts = true := by
  simp only [tradeAllowed, Bool.and_eq_true] at h
  exact h.1

theorem trade_pass_implies_spend (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) : q.spend <= p.maxSpend := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  have hs : spendAllowed p q = true := h.2.1.1.1.1.1.1.1.1
  simp only [spendAllowed, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.2

theorem trade_pass_implies_slippage (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) :
    q.requestedSlippageBps <= p.maxSlippageBps := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  have hs : slippageAllowed p q = true := h.2.1.1.1.1.1.1.1.2
  simp only [slippageAllowed, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.1

theorem trade_pass_implies_fee (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) : q.quotedFeeBps <= p.maxFeeBps := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  have hf : feeAllowed p q = true := h.2.1.1.1.1.1.1.2
  simp only [feeAllowed, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact hf.1

theorem trade_pass_implies_liquidity (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) :
    p.minLiquidityUsd <= q.reportedLiquidityUsd := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  have hl : liquidityAllowed p q = true := h.2.1.1.1.1.1.2
  simp only [liquidityAllowed, decide_eq_true_eq] at hl
  exact hl

theorem trade_pass_implies_target (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) : q.mintMatches = true := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  exact h.2.1.1.1.1.2

theorem trade_pass_implies_taker (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) : q.takerMatches = true := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  exact h.2.1.1.1.2

theorem trade_pass_implies_transaction (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) : q.transactionPresent = true := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  exact h.2.1.1.2

theorem trade_pass_implies_minimum_output (ap : AuthorityPolicy) (facts : MintFacts)
    (p : TradeLimits) (q : TradeQuote)
    (h : tradeAllowed ap facts p q = true) :
    minimumOutput q <= q.guaranteedOutput := by
  simp only [tradeAllowed, quoteAllowed, Bool.and_eq_true] at h
  simpa only [decide_eq_true_eq] using h.2.2

end Bound
