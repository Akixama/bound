/-
Replays `build/perp_trace.txt`, written by the LiteSVM test, through Lean's own model of the perp market.

  LEAN_PATH=../lean/.lake/build/lib/lean lean --run CheckPerpTrace.lean build/perp_trace.txt

Each line holds an instruction, the raw bytes of the Pyth account it read and the clock, whether it ran on
chain, and the market afterwards with every open position. Lean decodes the price account itself with
`Bound.Perp.decodePyth`, turns it into the oracle with `PythPrice.oracle`, and runs `Bound.Perp.step`.
The model must agree on whether every instruction succeeds, and the market must then equal
`Bound.Perp.apply`, position by position. Exits 1 at the first difference. When every instruction
matches, it adds the replay to the LiteSVM results in `build/perp_report.json`.
-/
import Bound.Perp
import Lean.Data.Json
open Bound Bound.Perp

def nats (s : String) : List Nat :=
  (s.splitOn " ").filterMap fun w => w.trimAscii.toString.toNat?

def parsePosition (s : String) : Option Position :=
  match nats s with
  | [l, size, entry, collateral, reserve, openedAt] => some { long := l == 1, size, entry, collateral, reserve, openedAt }
  | _ => none

def parseState (s : String) : Option State := do
  let parts := s.splitOn " ; "
  let [vault, pool, shares, fees] := nats (parts.headD "") | none
  let positions ← parts.tail.mapM parsePosition
  pure { vault, pool, shares, fees, positions }

/-- The oracle a line's instruction saw: Lean decodes the price account's bytes and reads the clock. -/
def parseOracle (feed : String) (s : String) : Except String Oracle := do
  let [h, now] := s.trimAscii.toString.splitOn " " | throw s!"bad oracle `{s}`"
  let some bytes := hexBytes h.toList | throw "the oracle bytes are not hex"
  let some now := now.toInt? | throw "bad clock"
  let some p := decodePyth bytes | throw "Lean cannot decode the price account"
  if p.feedId != feed then throw "the price account holds another feed"
  pure (p.oracle now)

def parseAction (feed : String) (act orc : String) : Except String Action := do
  let words := act.trimAscii.toString.splitOn " "
  let num (w : String) : Except String Nat := match w.toNat? with | some n => pure n | none => throw s!"bad number `{w}`"
  match words with
  | ["deposit", a] => pure (.deposit (← num a))
  | ["withdraw", a] => pure (.withdraw (← num a))
  | ["open", l, size, c] => pure (.openPosition (l == "1") (← num size) (← num c) (← parseOracle feed orc))
  | ["close", i] => pure (.close (← num i) (← parseOracle feed orc))
  | ["liquidate", i] => pure (.liquidate (← num i) (← parseOracle feed orc))
  | ["claim"] => pure .claim
  | _ => throw s!"unknown instruction `{act}`"

def oracleOf : Action → Option Oracle
  | .openPosition _ _ _ o | .close _ o | .liquidate _ o => some o
  | _ => none

def main (args : List String) : IO UInt32 := do
  let path := args.headD "build/perp_trace.txt"
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (·.trimAscii.toString != "")
  let some header := lines.head? | IO.eprintln "empty trace"; return 1
  let ["market", lev, maint, fee, profit, band, age, borrow, feed] := header.trimAscii.toString.splitOn " "
    | IO.eprintln s!"bad market line: {header}"; return 1
  let some [lev, maint, fee, profit, band, age, borrow] := [lev, maint, fee, profit, band, age, borrow].mapM String.toNat?
    | IO.eprintln "bad market numbers"; return 1
  let m : Market := { maxLeverage := lev, maintenanceBps := maint, feeBps := fee, maxProfit := profit, maxConfBps := band, maxAgeSec := age, borrowBps := borrow }
  unless decide m.Valid do
    IO.eprintln "the market in the trace is not valid"
    return 1
  let mut s := start
  let mut n := 0
  let mut ok := 0
  let mut refused := 0
  let mut badOracle := 0
  let mut liquidations := 0
  let mut mostOpen := 0
  let mut borrowed := 0
  for line in lines.tail do
    n := n + 1
    let [act, orc, res, st] := line.splitOn " | "
      | IO.eprintln s!"line {n}: cannot read the line"; return 1
    let a ← match parseAction feed act orc with
      | .ok a => pure a
      | .error e => IO.eprintln s!"line {n}: {e}"; return 1
    let some chain := parseState st | IO.eprintln s!"line {n}: bad state"; return 1
    let onChainOk := res.trimAscii.toString == "ok"
    let modelOk := (step m s a).isSome
    if modelOk != onChainOk then
      IO.eprintln s!"line {n}: `{act.trimAscii}` {res.trimAscii} on chain, but the model says {if modelOk then "ok" else "fail"}"
      return 1
    -- The borrow fee a settled position leaves in the pool: what it owed, up to what it was worth
    if onChainOk then
      borrowed := borrowed + match a with
        | .close i o | .liquidate i o => ((pick s.positions i).map fun (q, _) => min (q.borrow m o.now) (q.value o.price)).getD 0
        | _ => 0
    s := apply m s a
    if s != chain then
      IO.eprintln s!"line {n}: after `{act.trimAscii}` the model has {repr s}, the chain has {repr chain}"
      return 1
    if onChainOk then ok := ok + 1 else refused := refused + 1
    if (oracleOf a).any (·.ok m == false) then badOracle := badOracle + 1
    if onChainOk && act.startsWith "liquidate" then liquidations := liquidations + 1
    mostOpen := max mostOpen s.positions.length
  let replay := s!"Lean replayed {n} on-chain instructions ({ok} ran, {refused} refused, {badOracle} on an oracle price Lean rejects, {liquidations} liquidations): every one matches Bound.Perp.step"
  IO.println s!"Borrow fees left in the pool: {borrowed} micro-USDC"
  IO.println replay
  let results : System.FilePath := "build/perp_litesvm.json"
  if ← results.pathExists then
    match Lean.Json.parse (← IO.FS.readFile results) with
    | .ok j => IO.FS.writeFile "build/perp_report.json" (((j.setObjVal! "leanReplay" (.str replay)).setObjVal! "borrowPaid" (Lean.toJson borrowed)).pretty ++ "\n")
    | .error e => IO.eprintln s!"build/perp_litesvm.json: {e}"; return 1
  return 0
