import Lean.CoreM
import Lean.Replay

/-! An extra kernel replay of project modules together, against external imports only.
Run from the directory containing the rebuilt object files. This utility is outside
the import closure of every theorem. It uses the same Lean kernel as compilation. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let lines ← IO.FS.lines "modules"
  let roots := lines.map String.toName
  let mut deps : Array Import := #[]
  let mut added : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut thms := 0
  for m in lines do
    let parts ← readModuleDataParts #[System.FilePath.mk (m ++ ".olean")]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"no content in {m}"
    for i in data.imports do
      unless roots.contains i.module || deps.any (fun j => i.module == j.module) do
        deps := deps.push i
    for ci in data.constants do
      match ci with
      | .axiomInfo a => throw <| IO.userError s!"project axiom: {a.name}"
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      if let some prev := added[ci.name]? then
        if prev.type != ci.type then throw <| IO.userError s!"inconsistent declaration {ci.name}"
      added := added.insert ci.name ci
  IO.println s!"{roots.size} project modules, {deps.size} direct external imports"
  IO.println s!"{added.size} distinct project constants, {thms} theorem entries, {skipped} compiler-generated unsafe or partial entries excluded by replay"
  let env ← importModules deps {}
  for m in env.header.moduleNames do
    if roots.contains m then throw <| IO.userError s!"project module in starting environment: {m}"
  for (n, _) in added.toList do
    if (env.toKernelEnv.find? n).isSome then throw <| IO.userError s!"name already present before replay: {n}"
  IO.println "Base environment contains no project declarations."
  (← IO.getStdout).flush
  let checked ← env.replay added
  for (n, ci) in added.toList do
    unless ci.isUnsafe || ci.isPartial do
      let some actual := checked.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
      unless actual.type == ci.type do throw <| IO.userError s!"type changed for {n}"
  IO.println "Kernel replay completed. No project axioms."
