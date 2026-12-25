import Lean.CoreM
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile "AuditModules.txt").splitOn "\n").filterMap fun s =>
    if s.isEmpty then none else some s.toName
  for n in names do
    let file ← findOLean n
    let parts ← readModuleDataParts #[file]
    let some (md, _) := parts[0]? | throw <| IO.userError s!"Cannot read {n}"
    for name in md.constNames, ci in md.constants do
      if ci.isPartial || ci.isUnsafe then
        IO.println s!"{n}   {name}   partial={ci.isPartial}   unsafe={ci.isUnsafe}   theorem={ci.isTheorem}"
