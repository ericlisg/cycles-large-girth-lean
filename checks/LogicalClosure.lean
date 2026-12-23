import Lean.CoreM
import Lean.Replay
/-! Replay every proof-bearing declaration with its complete logical dependency
closure from an empty Lean kernel environment. The same Lean kernel is used
twice. Run after a fresh build with Lean 4.33.1, for instance
`lean -j1 --run ../checks/LogicalClosure.lean .` from the lean directory.
This checker is not imported by any proof. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some dir := args[0]? | throw (IO.userError "expected source directory")
  let lines ← IO.FS.lines (System.FilePath.mk (dir ++ "/modules"))
  let roots := lines.map String.toName
  unless roots.size > 0 && roots.toList.Nodup do
    throw <| IO.userError "Expected a nonempty list of distinct modules"
  let mut seen : NameSet := {}
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut declarations := 0
  let skipped := 0
  let mut deps : Array Import := #[]
  for m in lines do
    let file := System.FilePath.mk (dir ++ "/" ++ m ++ ".olean")
    if ← (OLeanLevel.server.adjustFileName file).pathExists then
      throw <| IO.userError s!"Unexpected server data at {file}"
    if ← (OLeanLevel.private.adjustFileName file).pathExists then
      throw <| IO.userError s!"Unexpected private data at {file}"
    let parts ← readModuleDataParts #[file]
    let some (mod, _) := parts[0]? | throw <| IO.userError s!"no module data {file}"
    for dep in mod.imports do
      unless roots.contains dep.module || deps.any (·.module == dep.module) do
        deps := deps.push dep
    for ci in mod.constants do
      declarations := declarations + 1
      if seen.contains ci.name then throw <| IO.userError s!"Duplicate {ci.name}"
      seen := seen.insert ci.name
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unexpected excluded helper {ci.name}"
      project := project.insert ci.name ci
  IO.println s!"{declarations} entries, {skipped} generated partials, {project.size} logical entries"
  let base ← importModules deps {}
  for m in base.header.moduleNames do
    if roots.contains m then throw <| IO.userError s!"Project module imported as external dependency {m}"
  for n in seen do
    if (base.toKernelEnv.find? n).isSome then throw <| IO.userError s!"Name collision {n}"
  let mut todo := project.toList.map Prod.fst
  let mut closure : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if closure.contains n then continue
    let some ci := (project[n]? <|> base.toKernelEnv.find? n) | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Partial dependency {n}"
    closure := closure.insert n ci
    if let .axiomInfo _ := ci then
      axioms := axioms.insert n
      if ![ `propext, `Classical.choice, `Quot.sound ].contains n then
        throw <| IO.userError s!"Unexpected axiom {n}"
    if let .inductInfo v := ci then
      todo := v.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      if !closure.contains d then todo := d :: todo
  IO.println s!"Full closure size {closure.size}, axioms {axioms.toList}"
  (← IO.getStdout).flush
  let fresh ← mkEmptyEnvironment
  let checked ← fresh.replay closure
  for (n,ci) in closure.toList do
    let some actual := checked.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
    unless ci.levelParams == actual.levelParams && ci.type == actual.type &&
        ci.value? (allowOpaque:=true) == actual.value? (allowOpaque:=true) do
      throw <| IO.userError s!"Incorrect replay {n}"
  IO.println "All logical declarations and transitive dependencies replayed from an empty kernel environment."
