import Lean.CoreM
import Lean.Replay

/-! Inspect dependencies of all logical declarations from the project modules. -/
open Lean

def main : IO Unit := do
  let mut excluded : NameSet := {}
  let mut checked := #[]
  for m in (← IO.FS.lines "modules") do
    let parts ← readModuleDataParts #[System.FilePath.mk (m ++ ".olean")]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"no content in {m}"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Outside replay in {m}: {ci.name} (unsafe = {ci.isUnsafe}, partial = {ci.isPartial})"
        excluded := excluded.insert ci.name
      else
        checked := checked.push ci
  for ci in checked do
    for n in ci.getUsedConstantsAsSet do
      if excluded.contains n then
        throw <| IO.userError s!"reference to {n} from {ci.name}"
      if n == `sorryAx then
        throw <| IO.userError s!"sorryAx in {ci.name}"
  IO.println s!"No references to the excluded declarations or sorryAx from the {checked.size} remaining entries."
