import Lean

/-! Recheck the project in one kernel environment initialized with just
the external dependencies. Run with "lake env lean --run Replay.lean".
This executable is separate from the proof modules. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let some (root, _) := (← readModuleDataParts #[← findOLean `RecursiveTSP])[0]? | throw <| IO.userError "Missing root module"
  let mut external : NameSet := {}
  let mut included : NameSet := {}
  let mut project : Std.HashMap Name ConstantInfo := {}
  for imp in root.imports do
    if imp.module == `Init then continue
    if imp.module.getRoot != `RecursiveTSP then
      throw <| IO.userError s!"Unexpected root import {imp.module}"
    let some (part, _) := (← readModuleDataParts #[← findOLean imp.module])[0]? | throw <| IO.userError "Missing module"
    included := included.insert imp.module
    for dep in part.imports do
      if dep.module.getRoot != `RecursiveTSP then
        external := external.insert dep.module
      else if !root.imports.any (fun i => i.module == dep.module) then
        throw <| IO.userError s!"Missing module {dep.module} in root"
    for name in part.constNames, ci in part.constants do
      if ci.isUnsafe || ci.isPartial then
        if !name.toString.endsWith "._impl" then throw <| IO.userError s!"Unexpected unsafe declaration {name}"
        continue
      if ci.isAxiom then
        throw <| IO.userError s!"Rejected declaration {name}"
      project := project.insert name ci
  if project.size == 0 then throw <| IO.userError "Empty project"
  let deps : Array Import := external.toList.toArray.map fun n => {module := n}
  let env ← importModules deps {} 0
  if env.header.moduleNames.any (fun m => m.getRoot == `RecursiveTSP) then
    throw <| IO.userError "Proof modules already loaded in base environment"
  IO.println s!"Replaying {project.size} declarations from {included.toList.length} modules."
  let checked ← env.toKernelEnv.replay project
  for (name, _) in project.toList do
    if (checked.find? name).isNone then
      throw <| IO.userError s!"Constant not replayed: {name}"
  IO.println "Lean kernel accepted the project."
