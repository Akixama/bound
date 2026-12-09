/-
LeanPad's proof audit. It reads the compiled LeanPad modules, runs none of their code, and asks of every
declaration what it rests on, down to the axioms, the way `#print axioms` does.

  lean --run Audit.lean          prints the audit as JSON and exits 1 when anything is wrong

A declaration is wrong when it rests on `sorry`, on an axiom that is not one of Lean's three
(`propext`, `Classical.choice`, `Quot.sound`), or on compiled code giving the answer, as `native_decide` does.
-/
import Lean
open Lean

def boundModules : Array Name :=
  #[`Bound.Bytes, `Bound.Gate, `Bound.Mint, `Bound.Trade, `Bound.Tx, `Bound.TxCheck, `Bound.Curve, `Bound.Launch, `Bound.Crypto, `Bound.Launchpads, `Bound.Html, `Bound.Perp]

def leansOwn : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every axiom a constant rests on. -/
def axiomsOf (env : Environment) (c : Name) : IO (Array Name) := do
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO { fileName := "audit", fileMap := default } { env }
  return axs.qsort Name.lt

def problem (ax : Name) : Option String :=
  if ax == ``sorryAx then some "unfinished: rests on sorry"
  else if (ax.toString.splitOn "native").length > 1 then some "accepted because compiled code gave the answer"
  else if leansOwn.contains ax then none
  else some s!"rests on the axiom {ax}, which is not one of Lean's three"

/-- Theorems Lean writes itself: injectivity, sizes, equation lemmas and structure fields. -/
def leanWrote (env : Environment) (name : Name) : Bool :=
  name.isInternal || env.isProjectionFn name ||
  match name with
  | .str _ s => s == "inj" || s == "injEq" || s == "sizeOf_spec" || s.startsWith "eq_" || s == "eq_def" || s == "ofNat_ctorIdx"
  | _ => false

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (boundModules.map fun m => { module := m }) {}
  let mut theorems : Array Json := #[]
  let mut problems : Array Json := #[]
  let mut declarations := 0
  let mut onNone := 0
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless boundModules.contains modName do continue
    declarations := declarations + 1
    let axs ← axiomsOf env name
    for ax in axs do
      if let some why := problem ax then
        problems := problems.push (Json.mkObj [("name", toJson name.toString), ("why", toJson why)])
    if info matches .thmInfo _ then
      unless leanWrote env name do
        if axs.isEmpty then onNone := onNone + 1
        let doc := (← findDocString? env name).getD ""
        theorems := theorems.push <| Json.mkObj
          [("name", toJson name.toString), ("module", toJson modName.toString),
           ("axioms", toJson (axs.map Name.toString)), ("doc", toJson (doc.trimAscii.toString))]
  let sorted := theorems.qsort fun a b => (a.getObjValAs? String "name" |>.toOption.getD "") < (b.getObjValAs? String "name" |>.toOption.getD "")
  let mut promises : Array Json := #[]
  for field in getStructureFields env `Bound.Launch.Promises do
    let doc := (← findDocString? env (`Bound.Launch.Promises ++ field)).getD ""
    promises := promises.push (Json.mkObj [("name", toJson field.toString), ("doc", toJson doc.trimAscii.toString)])
  let mut perpPromises : Array Json := #[]
  for field in getStructureFields env `Bound.Perp.Promises do
    let doc := (← findDocString? env (`Bound.Perp.Promises ++ field)).getD ""
    perpPromises := perpPromises.push (Json.mkObj [("name", toJson field.toString), ("doc", toJson doc.trimAscii.toString)])
  let out := Json.mkObj
    [("lean", toJson Lean.versionString), ("modules", toJson (boundModules.map Name.toString)),
     ("declarations", toJson declarations), ("theoremCount", toJson sorted.size),
     ("restingOnNoAxiom", toJson onNone), ("problems", Json.arr problems), ("ok", toJson problems.isEmpty),
     ("promises", Json.arr promises), ("perpPromises", Json.arr perpPromises), ("theorems", Json.arr sorted)]
  IO.println out.compress
  return if problems.isEmpty then 0 else 1
