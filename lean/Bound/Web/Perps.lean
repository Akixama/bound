import Bound.Web.Pages
import Bound.Perp

/-!
# Perps

The perps page. Pyth's price accounts are derived, read and decoded in Lean; the trade ticket runs
through `Bound.Perp.step` itself; and the market's parameters get a certificate Lean checks.
-/

namespace Bound.Web
open Lean Bound.Html Bound.Perp

structure PerpFeed where
  symbol : String
  name : String
  feedId : String

/-- The markets. Each is a Pyth feed whose sponsored account Lean derives and reads. -/
def perpFeeds : List PerpFeed :=
  [⟨"SOL", "Solana", "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d"⟩,
   ⟨"BTC", "Bitcoin", "e62df6c8b4a85fe1a67db44dc12de5db330f7ac66b72dc658afedf0f4a415b43"⟩]

structure OracleRead where
  key : String
  pyth : PythPrice
  oracle : Oracle

/-- Every feed's account, read in one request and checked: Pyth's receiver program owns it, it is fully
    verified, and it carries the feed it was derived from. -/
def readOracles : IO (List (PerpFeed × Except String OracleRead)) := do
  let keys := perpFeeds.map fun f => (feedAccount f.feedId).map base58Encode
  let accounts ← getAccounts (keys.filterMap id).toArray 2000
  let now : Int := ((← wallMs) / 1000 : Nat)
  let mut i := 0
  let mut out := []
  for (f, k) in perpFeeds.zip keys do
    match k with
    | none => out := out ++ [(f, .error "Lean could not derive the price account")]
    | some key =>
      let r : Except String OracleRead := match accounts[i]?.join with
        | none => .error "Price account not found"
        | some a =>
          if a.owner != pythReceiver then .error "Not owned by Pyth's receiver program"
          else match decodePyth a.data with
            | none => .error "Price account could not be decoded"
            | some p => if p.feedId != f.feedId then .error "The account holds another feed"
              else .ok { key, pyth := p, oracle := p.oracle now }
      i := i + 1
      out := out ++ [(f, r)]
  return out

structure PerpInput where
  market : String := "SOL"
  side : String := "long"
  collateral : String := "100"
  leverage : String := "10"
  pool : String := "250000"
  maxLeverage : String := "20"
  maintenanceBps : String := "250"
  feeBps : String := "6"
  maxProfit : String := "5"
  maxConfBps : String := "100"
  maxAgeSec : String := "60"
  borrowBps : String := "1"
  deriving Inhabited

/-- One price the position could close at. -/
structure Scenario where
  label : String
  price : Nat
  value : Nat
  payout : Nat
  liquidatable : Bool

structure PerpResult where
  input : PerpInput
  market : Market
  checks : List Bool
  valid : Bool
  certified : Bool
  axioms : List String
  certificate : String
  output : String
  oracles : List (PerpFeed × Except String OracleRead)
  chosen : Option OracleRead
  long : Bool
  collateral : Nat
  leverage : Nat
  pool : Nat
  size : Nat
  opens : List Bool
  accepted : Bool
  position : Position
  liq : Nat
  /-- Lean's own check of the liquidation price: liquidatable there, and not one micro-dollar past it. -/
  liqExact : Bool
  /-- The borrow fee for a day held, and the liquidation price after it. -/
  borrowDay : Nat
  liqDay : Nat
  cap : Nat
  scenarios : List Scenario

def perpCertificate (m : Market) : String :=
  s!"import Bound.Perp
open Bound.Perp

/-- A perpetual market on LeanPad. -/
def market : Market :=
  \{ maxLeverage := {m.maxLeverage}, maintenanceBps := {m.maintenanceBps}, feeBps := {m.feeBps},
    maxProfit := {m.maxProfit}, maxConfBps := {m.maxConfBps}, maxAgeSec := {m.maxAgeSec}, borrowBps := {m.borrowBps} }

/-- Lean works out that the parameters are stated well. -/
theorem stated : market.Valid := by decide

/-- So every promise in `Bound.Perp.Promises` holds for this market. -/
theorem proven : Promises market := bound market stated

#print axioms proven
"

def perpCheck (i : PerpInput) : IO PerpResult := do
  let n (s : String) (d cap : Nat) (what : String) : IO Nat := match parseScaled s d with
    | .ok v => if v ≤ cap then pure v else throw <| IO.userError s!"{what} is too large"
    | .error e => throw <| IO.userError s!"{what}: {e}"
  let m : Market := { maxLeverage := ← n i.maxLeverage 0 1000000 "Max leverage", maintenanceBps := ← n i.maintenanceBps 0 1000000 "Maintenance margin", feeBps := ← n i.feeBps 0 1000000 "Fee", maxProfit := ← n i.maxProfit 0 1000000 "Profit cap", maxConfBps := ← n i.maxConfBps 0 1000000 "Confidence band", maxAgeSec := ← n i.maxAgeSec 0 1000000 "Oldest price", borrowBps := ← n i.borrowBps 0 1000000 "Borrow fee" }
  let collateral ← n i.collateral 6 1000000000000000 "Collateral"
  let leverage ← n i.leverage 0 1000 "Leverage"
  let pool ← n i.pool 6 1000000000000000000 "Pool"
  let input := { i with market := if perpFeeds.any (·.symbol == i.market) then i.market else "SOL", side := if i.side == "short" then "short" else "long" }
  let long := input.side == "long"
  let valid := decide m.Valid
  let source := perpCertificate m
  let (certified, axioms, output) ← if valid then compileCertificate source else pure (false, [], "")
  let oracles ← readOracles
  let chosen := (oracles.find? (·.1.symbol == input.market)).bind (·.2.toOption)
  let o : Oracle := (chosen.map (·.oracle)).getD ⟨0, 0, 0, 0⟩
  let price := o.price
  let s0 := apply m start (.deposit pool)
  let size := if price == 0 then 0 else sizeFor m collateral leverage price
  let q := opened m long size collateral price o.now
  let liq := liquidationPrice m q
  let next := if long then liq + 1 else liq - 1
  let day := o.now + 86400
  let point (lbl : String) (p : Nat) : Scenario := { label := lbl, price := p, value := q.value p, payout := payout m q p o.now, liquidatable := q.liquidatable m p o.now }
  let moves : List Int := [-20, -10, -5, -2, 0, 2, 5, 10, 20]
  let marks := moves.map fun pct => point (if pct == 0 then "Entry" else if pct > 0 then s!"+{pct}%" else s!"{pct}%") (((price : Int) * (100 + pct)).toNat / 100)
  let cap := capPrice q
  let extra := (if 0 < liq ∧ liq < 4 * price then [point "Liquidation" liq] else []) ++ (if 0 < cap then [point "Win cap" cap] else [])
  let scenarios := if price == 0 then [] else (marks ++ extra).toArray.qsort (fun a b => a.price < b.price) |>.toList
  return { input, market := m, checks := validChecks m, valid, certified, axioms, certificate := source, output, oracles, chosen, long, collateral, leverage, pool, size, opens := openChecks m s0 long size collateral o, accepted := valid && (step m s0 (.openPosition long size collateral o)).isSome, position := q, liq, liqExact := q.liquidatable m liq o.now && !q.liquidatable m next o.now, borrowDay := q.borrow m day, liqDay := liquidationPrice m q day, cap, scenarios }

/-! ## The page -/

def money (micro : Nat) (digits : Nat := 2) : String := "$" ++ decimal micro 6 digits

def perpConditions : List (String × String) :=
  [("Leverage at least 1x", "1 ≤ m.maxLeverage"), ("Leverage at most 100x", "m.maxLeverage ≤ 100"),
   ("Fee at most 1%", "m.feeBps ≤ maxFeeBps"), ("A maintenance margin", "0 < m.maintenanceBps"),
   ("A new position is healthy", "maintenance × maxLeverage < 100%"), ("A win is possible", "1 ≤ m.maxProfit"),
   ("Win cap at most 100x", "m.maxProfit ≤ 100"), ("Confidence band at most 10%", "m.maxConfBps ≤ 1000"),
   ("Prices expire", "0 < m.maxAgeSec"), ("No price older than 5 minutes", "m.maxAgeSec ≤ 300"),
   ("Borrow fee at most 0.1% an hour", "m.borrowBps ≤ maxBorrowBps")]

/-- Why an oracle price does or does not trade under `m`. -/
def oracleVerdict (m : Market) (o : Oracle) : String :=
  if o.ok m then "Trades under these rules"
  else if o.price == 0 then "Refused: not a verified price"
  else if o.age > m.maxAgeSec then s!"Refused: {o.age}s old"
  else "Refused: confidence band too wide"

def oracleCards (m : Market) (oracles : List (PerpFeed × Except String OracleRead)) (selected : String) : String :=
  "<div class='pad-cards perp-feeds'>" ++ String.join (oracles.map fun (f, r) =>
    let head := s!"<div class='pad-name'><strong>{f.symbol}-PERP</strong><code>{match r with | .ok x => shortKey x.key | .error _ => "Pyth"}</code></div>"
    let body := match r with
      | .error e => s!"<p class='pad-verdict fail'>{esc e}</p>"
      | .ok x => s!"<dl><div><dt>Pyth price</dt><dd>{money x.oracle.price}</dd></div><div><dt>Confidence</dt><dd>± {money x.oracle.conf 4}</dd></div><div><dt>Age</dt><dd>{x.oracle.age}s</dd></div></dl><p class='perp-verdict'><span class='pad-verdict {cls (x.oracle.ok m)}'>{oracleVerdict m x.oracle}</span></p>"
    s!"<div class='pad-card{if f.symbol == selected then " selected" else ""}'>{head}{body}</div>") ++ "</div>"

def segmented (name : String) (options : List (String × String)) (current : String) : String :=
  "<div class='seg' role='radiogroup'>" ++ String.join (options.map fun (v, lbl) =>
    s!"<label><input type='radio' name='{name}' value='{v}'{if v == current then " checked" else ""}><span>{lbl}</span></label>") ++ "</div>"

def ticketForm (i : PerpInput) (error : Option String) : String :=
  let field (lbl name value unit : String) :=
    s!"<label>{lbl}<span class='unit-input'><input name='{name}' inputmode='decimal' value='{esc value}'><span>{unit}</span></span></label>"
  let d : PerpInput := {}
  let custom := i.maxLeverage != d.maxLeverage || i.maintenanceBps != d.maintenanceBps || i.feeBps != d.feeBps || i.maxProfit != d.maxProfit || i.maxConfBps != d.maxConfBps || i.maxAgeSec != d.maxAgeSec || i.borrowBps != d.borrowBps
  "<form class='panel launch-form' method='get' action='/perps#ticket'>" ++
  segmented "market" (perpFeeds.map fun f => (f.symbol, f.symbol ++ "-PERP")) i.market ++
  segmented "side" [("long", "Long"), ("short", "Short")] i.side ++
  "<div class='launch-pair'>" ++ field "Collateral" "collateral" i.collateral "USDC" ++ field "Leverage" "leverage" i.leverage "x" ++ "</div>" ++
  field "LP pool" "pool" i.pool "USDC" ++
  s!"<details class='perp-params'{if custom then " open" else ""}><summary>Market parameters</summary><div class='perp-params-body'>" ++
  "<div class='launch-pair'>" ++ field "Max leverage" "maxLeverage" i.maxLeverage "x" ++ field "Maintenance" "maintenanceBps" i.maintenanceBps "bps" ++ "</div>" ++
  "<div class='launch-pair'>" ++ field "Fee" "feeBps" i.feeBps "bps" ++ field "Win cap" "maxProfit" i.maxProfit "x" ++ "</div>" ++
  "<div class='launch-pair'>" ++ field "Confidence band" "maxConfBps" i.maxConfBps "bps" ++ field "Oldest price" "maxAgeSec" i.maxAgeSec "s" ++ "</div>" ++
  "<div class='launch-pair'>" ++ field "Borrow fee" "borrowBps" i.borrowBps "bps/h" ++ "</div>" ++
  "</div></details>" ++
  "<p class='trade-note'>A paper position: Lean runs it through the same <code>step</code> its proofs are about, against an LP pool of the size you state. To open a real one on devnet, use <a class='text-link' href='#devnet'>Live on devnet</a>.</p>" ++
  s!"<button class='button-primary wide' type='submit'>Check with Lean {iArrow}</button>" ++
  (match error with | some e => s!"<p class='trade-error' role='alert'>{esc e}</p>" | none => "") ++ "</form>"

def hypRow (lbl expr fact : String) (ok : Bool) : String :=
  s!"<div class='hyp {cls ok}'><span class='hyp-label'><strong>{lbl}</strong><code>{esc expr}</code></span><span class='hyp-fact'>{fact}</span><span class='hyp-mark'>{if ok then iCheck else iX}</span></div>"

def ticketGoal (r : PerpResult) : String :=
  let sym := r.input.market
  let q := r.position
  let o : Oracle := (r.chosen.map (·.oracle)).getD ⟨0, 0, 0, 0⟩
  let notionalNow := notional r.size o.price
  let facts := [
    ("Oracle price is good", "o.ok m", if o.price == 0 then "no price" else s!"{money o.price} ± {money o.conf 4}, {o.age}s old"),
    ("Size is not zero", "0 < notional", money notionalNow),
    ("Collateral covers the fee", "openFee < c", s!"{money (openFee r.market r.size o.price) 4} < {money r.collateral}"),
    ("Within the leverage cap", "notional ≤ maxLeverage × col", s!"{money notionalNow} ≤ {r.market.maxLeverage} × {money q.collateral}"),
    ("The pool can pay the largest win", "reserved + reserve ≤ pool", s!"{money q.reserve} ≤ {money r.pool}")]
  let rows := (if r.valid then [] else [hypRow "The market is valid" "m.Valid" "see its rules below" false]) ++
    (facts.zip r.opens).map fun (x : (String × String × String) × Bool) => let ((lbl, expr, fact), ok) := x; hypRow lbl expr fact ok
  s!"<div class='panel goal launch-goal'><div class='goal-head'><div class='goal-title'><strong>{if r.accepted then "Opens" else "Refused"}</strong><span>s : State · {sym}-PERP</span></div><span class='goal-engine'>Lean 4.36.0</span></div><div class='goal-body'>{String.join rows}" ++
  s!"<div class='goal-target {cls r.accepted}'><code><span class='turnstile'>⊢</span> step m s (.openPosition …) ≠ none</code><strong>{if r.accepted then "Opens" else "Refused"}</strong></div>" ++
  (if r.valid then "<p class='launch-axioms'>These five checks are exactly when <code>step</code> opens a position: <code>openChecks_iff</code> proves it</p>"
   else "<p class='launch-axioms'>LeanPad opens no position in a market whose rules are not valid, since its promises would not hold</p>") ++ "</div></div>"

def positionFacts (r : PerpResult) : String :=
  let q := r.position
  let sym := r.input.market
  let liqText := if r.liq == 0 || (!r.long && r.liq ≥ 4 * q.entry) then "None in range" else money r.liq
  s!"<div><dl class='metric-grid perp-metrics'><div><dt>{if r.long then "Long" else "Short"}</dt><dd>{decimal r.size 9 4} {sym}</dd></div><div><dt>Notional at entry</dt><dd>{money (notional q.size q.entry)}</dd></div>" ++
  s!"<div><dt>Entry, from Pyth</dt><dd>{money q.entry}</dd></div><div><dt>Open fee</dt><dd>{money (openFee r.market r.size q.entry) 4}</dd></div>" ++
  s!"<div><dt>Collateral after fee</dt><dd>{money q.collateral}</dd></div><div><dt>Pool reserves for it</dt><dd>{money q.reserve}</dd></div>" ++
  let liqDayText := if r.liqDay == 0 || (!r.long && r.liqDay ≥ 4 * q.entry) then "None in range" else money r.liqDay
  s!"<div><dt>Liquidation price</dt><dd class='down'>{liqText}</dd></div><div><dt>Win stops growing at</dt><dd>{money r.cap}</dd></div>" ++
  s!"<div><dt>Borrow fee, a day</dt><dd>{money r.borrowDay 4}</dd></div><div><dt>Liquidation after a day</dt><dd class='down'>{liqDayText}</dd></div></dl>" ++
  (if r.liqExact then s!"<p class='footnote'>Lean finds the liquidation price by bisection on its own <code>liquidatable</code>: at {money r.liq} the position can be liquidated, one micro-dollar {if r.long then "higher" else "lower"} it cannot.</p>" else "") ++ "</div>"

def scenarioTable (r : PerpResult) : String :=
  let row (s : Scenario) :=
    let pnl : Int := (s.payout : Int) - r.collateral
    let pnlText := (if pnl ≥ 0 then "+" else "−") ++ money pnl.natAbs
    let state := if s.liquidatable then "<span class='pad-verdict fail'>Liquidatable</span>" else "<span class='pad-verdict pass'>Healthy</span>"
    s!"<div class='perp-row{if s.label == "Entry" || s.label == "Liquidation" || s.label == "Win cap" then " marked" else ""}'><span>{s.label}</span><span class='row-num'>{money s.price}</span><span class='row-num'>{money s.value}</span><span class='row-num'>{money s.payout}</span><span class='row-num {if pnl ≥ 0 then "up" else "down"}'>{pnlText}</span><span>{state}</span></div>"
  "<div><div class='panel perp-table'><div class='perp-row perp-head'><span>Price</span><span>Oracle</span><span>Position value</span><span>A close pays</span><span>Profit and loss</span><span>State</span></div>" ++
  String.join (r.scenarios.map row) ++ "</div>" ++
  "<p class='footnote'>Every row is Lean's <code>value</code>, <code>payout</code> and <code>liquidatable</code> at that price, the moment the position opens; each hour held, the borrow fee comes off what a close pays. A loss never takes more than the collateral, and past the win cap the position gains nothing more, so the pool never owes more than it set aside.</p></div>"

def marketSection (r : PerpResult) (audit : Option Json) : String :=
  let hyps := (perpConditions.zip r.checks).map fun (x : (String × String) × Bool) => let ((lbl, expr), ok) := x; hypRow lbl expr "" ok
  let goal := s!"<div class='panel goal launch-goal'><div class='goal-head'><div class='goal-title'><strong>{if r.certified then "Certified" else "Not valid"}</strong><span>m : Market</span></div><span class='goal-engine'>Lean 4.36.0</span></div><div class='goal-body'>{String.join hyps}" ++
    s!"<div class='goal-target {cls r.certified}'><code><span class='turnstile'>⊢</span> Promises market</code><strong>{if r.certified then "Proven" else "Not proven"}</strong></div>" ++
    (if r.certified then s!"<p class='launch-axioms'>Rests on {andList r.axioms}, Lean's own axioms, and nothing else</p>" else "") ++
    (if !r.valid then "<p class='launch-axioms'>Lean refuses to state a market that breaks a rule, so no certificate is written</p>"
     else if !r.certified then s!"<p class='launch-axioms'>Lean did not accept the certificate: {esc (r.output.take 300).toString}</p>" else "") ++ "</div></div>"
  "<section class='content-section' id='market'>" ++
  sectionHead "The market's rules are theorems" "The parameters above become a certificate. Lean checks that they are valid and proves every promise to traders and LPs for them" ++
  s!"<div class='launch-cert perp-cert'>{goal}<aside class='panel proof-aside'><h3>What the certificate proves</h3>{promiseList audit "perpPromises"}</aside></div>" ++
  s!"<div class='panel editor perp-editor'><div class='editor-top'><span class='editor-file'>Market.lean</span><span class='meta'>checked by Lean</span></div>{codeLines r.certificate "Market certificate" "cert-code"}</div></section>"

/-- The on-chain program, as LiteSVM ran it and Lean replayed it. -/
def perpProgramNote (report : Option Json) : String :=
  let body := match report with
    | none => "<p>BoundPerp, the on-chain program, is written in Lean in <code>onchain/BoundPerp.lean</code>. Build and test it locally to see its report here.</p>"
    | some r =>
      let n (k : String) : Nat := (natOf (r.getObjValD k)).getD 0
      let replay := str r "leanReplay"
      s!"<p>BoundPerp is written in Lean and compiled to a {commas (n "soBytes")} byte Solana program by lean-svm. In LiteSVM, against the real SPL Token program, a Pyth price account and the clock, it refused {n "refusedMarkets"} markets that break a rule. Then, while SOL wandered between {money (n "lowestPrice")} and {money (n "highestPrice")}, it ran {n "deposits"} deposits, {n "withdrawals"} withdrawals, {n "opens"} opens, {n "closes"} closes, {n "liquidations"} liquidations and {n "claims"} fee claims, and refused {n "refused"} instructions, {n "oracleRefusals"} of them on a stale, uncertain or partly verified price. The clock jumped hours ahead {n "clockJumps"} times, at a borrow fee of {n "borrowBps"} bps an hour, and the positions it settled left {money (n "borrowPaid")} of borrow fees in the pool. A stranger could not close a position, a liquidation could not pay anyone but its owner, an LP could not take more than their shares, and a price account Pyth does not own or another feed's was refused.</p>" ++
      (if replay.isEmpty then "" else s!"<p class='onchain-replay'><span class='turnstile'>⊢</span> {esc (replay.replace "Bound.Perp.step" "")}<code>Bound.Perp.step</code></p>") ++
      s!"<dl class='onchain-stats'><div><dt>Open</dt><dd>≤ {commas (n "cuOpenMax")} CU</dd></div><div><dt>Close</dt><dd>≤ {commas (n "cuCloseMax")} CU</dd></div><div><dt>Liquidate</dt><dd>≤ {commas (n "cuLiquidateMax")} CU</dd></div><div><dt>Deposit</dt><dd>≤ {commas (n "cuDepositMax")} CU</dd></div><div><dt>Devnet</dt><dd><a class='text-link' href='#devnet'>Deployed</a></dd></div><div><dt>Mainnet</dt><dd>Not deployed</dd></div></dl>"
  s!"<div class='onchain-note'><h3>The program behind it</h3>{body}</div>"

def perpsMain (result : Except String PerpResult) (input : PerpInput) (audit : Option Json) (report : Option Json := none) (devnet : String := "") : String :=
  let head := "<div class='content-section back-row'><a class='text-link' href='/'>← LeanPad</a></div>" ++
    "<section class='content-section' id='ticket'>" ++
    sectionHead "Perps whose rules are theorems" "An LP pool takes the other side of every position. Lean proves that the pool can always pay every open position its largest win, then runs your trade through the same step function, at a Pyth price it reads from Solana itself"
  match result with
  | .error e =>
    head ++ s!"<div class='launch-layout'>{ticketForm input (some e)}<div class='panel goal launch-goal'><div class='goal-head'><div class='goal-title'><strong>Not checked</strong><span>s : State</span></div><span class='goal-engine'>Lean 4</span></div><div class='goal-body goal-wait'>Fix the numbers to see the goal</div></div></div></section>"
  | .ok r =>
    head ++ oracleCards r.market r.oracles r.input.market ++
    s!"<div class='launch-layout'>{ticketForm r.input none}{ticketGoal r}</div>" ++
    (if r.scenarios.isEmpty || !r.accepted then "" else s!"<div class='perp-position'>{positionFacts r}{scenarioTable r}</div>") ++
    perpProgramNote report ++ "</section>" ++ devnet ++ marketSection r audit ++
    "<section class='content-section' id='perp-limits'>" ++ sectionHead "What this is, and is not" "" ++
    "<dl class='reality-list'><div class='reality-row'><dt>Paper positions</dt><dd>The proofs are about the model in <code>Bound/Perp.lean</code>, and this page runs that model. The on-chain program, BoundPerp, is tested against it in LiteSVM and replayed by Lean, not proven to follow it. It runs on devnet, where its tokens have no value, and is not deployed to mainnet.</dd></div>" ++
    "<div class='reality-row'><dt>No funding rate</dt><dd>A position pays a fee to open and to close, and a borrow fee to the LPs while it is open. Longs and shorts pay each other nothing: the pool is the other side of both. A liquidator keeps only the position account's rent.</dd></div>" ++
    "<div class='reality-row'><dt>Oracle prices</dt><dd>Positions open and close at the Pyth price, with no price impact, as long as the price is verified, fresh and within the confidence band.</dd></div>" ++
    "<div class='reality-row'><dt>Capped wins</dt><dd>A position wins at most its cap times its collateral. The cap is what lets the pool reserve every win in advance.</dd></div></dl></section>"

end Bound.Web
