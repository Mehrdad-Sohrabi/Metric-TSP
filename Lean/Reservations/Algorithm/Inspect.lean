import Lean.CoreM
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile "AuditModules.txt").splitOn "\n").filterMap fun s =>
    if s.isEmpty then none else some s.toName
  for n in names do
    let file ← findOLean n
    let privateFile := OLeanLevel.private.adjustFileName file
    let files := if ← privateFile.pathExists then
      #[file, OLeanLevel.server.adjustFileName file, privateFile]
    else #[file]
    let parts ← readModuleDataParts files
    let some (md, _) := parts.back? | throw <| IO.userError s!"Cannot read {n}"
    unless !md.isModule || files.size == 3 do
      throw <| IO.userError s!"Missing private data for {n}"
    for name in md.constNames, ci in md.constants do
      if ci.isPartial || ci.isUnsafe then
        IO.println s!"{n}   {name}   partial={ci.isPartial}   unsafe={ci.isUnsafe}   theorem={ci.isTheorem}"
        if ci.isTheorem then throw <| IO.userError s!"Unsafe or partial theorem: {name}"
