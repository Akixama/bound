/-
Replays `build/trace.txt`, written by the LiteSVM test, through Lean's own model of the launchpad.

  LEAN_PATH=../lean/.lake/build/lib/lean lean --run CheckTrace.lean build/trace.txt

For every instruction the program ran on chain, `Bound.Launch.step` must agree on whether it succeeds,
and the curve account afterwards must equal `Bound.Launch.apply`. Exits 1 at the first difference.
When every instruction matches, it adds the replay to the LiteSVM results in `build/report.json`.
-/
import Bound.Launch
import Lean.Data.Json
open Bound.Launch

def nats (s : String) : List Nat :=
  (s.splitOn " ").filterMap fun w => w.trimAscii.toString.toNat?

def parseAction (s : String) : Option Action :=
  match (s.trimAscii.toString.splitOn " ") with
  | ["buy", x, y] => do pure (.buy (← x.toNat?) (← y.toNat?))
  | ["sell", x, y] => do pure (.sell (← x.toNat?) (← y.toNat?))
  | ["claim"] => some .claim
  | ["migrate"] => some .migrate
  | _ => none

def parseState : List Nat → Option State
  | [a, b, c, d, e, f, g, h, i, j] =>
    some { vSol := a, vTok := b, realSol := c, sold := d, held := e, burned := f, fees := g, vault := h,
           complete := i == 1, migrated := j == 1 }
  | _ => none

def main (args : List String) : IO UInt32 := do
  let path := args.headD "build/trace.txt"
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (·.trimAscii.toString != "")
  let some header := lines.head? | IO.eprintln "empty trace"; return 1
  let [vSol, vTok, supply, pool, fee, grad] := nats header
    | IO.eprintln s!"bad launch line: {header}"; return 1
  let l : Launch := { virtualSol := vSol, virtualTokens := vTok, curveSupply := supply, poolReserve := pool,
                      feeBps := fee, graduationSol := grad }
  unless decide l.Valid do
    IO.eprintln "the launch in the trace is not valid"
    return 1
  let mut s := start l
  let mut n := 0
  let mut ok := 0
  let mut refused := 0
  let mut pool := 0
  for line in lines.tail do
    n := n + 1
    let [act, res, st] := line.splitOn " | "
      | IO.eprintln s!"line {n}: cannot read `{line}`"; return 1
    let some a := parseAction act | IO.eprintln s!"line {n}: unknown instruction `{act}`"; return 1
    let some chain := parseState (nats st) | IO.eprintln s!"line {n}: bad state `{st}`"; return 1
    let onChainOk := res.trimAscii.toString == "ok"
    if (step l s a).isSome != onChainOk then
      IO.eprintln s!"line {n}: `{act}` {res.trimAscii} on chain, but the model says {if (step l s a).isSome then "ok" else "fail"}"
      return 1
    s := apply l s a
    if s != chain then
      IO.eprintln s!"line {n}: after `{act}` the model has {repr s}, the chain has {repr chain}"
      return 1
    if onChainOk then ok := ok + 1 else refused := refused + 1
    if s.migrated then pool := pool + 1
  let replay := s!"Lean replayed {n} on-chain instructions ({ok} ran, {refused} refused, {pool} after migration): every one matches Bound.Launch.step"
  IO.println replay
  let results : System.FilePath := "build/litesvm.json"
  if ← results.pathExists then
    match Lean.Json.parse (← IO.FS.readFile results) with
    | .ok j => IO.FS.writeFile "build/report.json" ((j.setObjVal! "leanReplay" (.str replay)).pretty ++ "\n")
    | .error e => IO.eprintln s!"build/litesvm.json: {e}"; return 1
  return 0
