import Lean.CoreM
import Lean.Replay

/-!
Recheck the mathematical declarations in the listed modules against the union of
their external imports. Read all three parts of each module that uses the Lean module system.
The script fails if any working module is already imported by the base environment.
-/
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile "AuditModules.txt").splitOn "\n").filterMap fun s =>
    if s.isEmpty then none else some s.toName
  let selected : NameSet := names.foldl (fun acc n => acc.insert n) ∅
  if names.length != (← IO.FS.readFile "ModuleCount.txt").trimAscii.toString.toNat?.getD 0 || names.isEmpty || selected.toList.length != names.length then
    throw <| IO.userError "The module list is incomplete or contains duplicates"
  let mut seen : NameSet := ∅
  let mut base := #[]
  let mut added : Std.HashMap Name ConstantInfo := {}
  let mut variants := 0
  let mut count := 0
  let mut skip := 0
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
    for imp in md.imports do
      unless selected.contains imp.module || seen.contains imp.module do
        seen := seen.insert imp.module
        base := base.push imp
    for name in md.constNames, ci in md.constants do
      count := count + 1
      if ci.isPartial || ci.isUnsafe then skip := skip + 1
      if let some old := added[name]? then
        unless old == ci do
          -- Equation lemmas can be generated independently in two imports.
          -- Check both proofs. A fresh name keeps the second declaration
          -- from shadowing the first while preserving its exact proof term.
          match old, ci with
          | .thmInfo a, .thmInfo b =>
            unless a.name == b.name && a.type == b.type &&
                a.levelParams == b.levelParams && a.all == b.all do
              throw <| IO.userError s!"Different theorem types for {name}"
            let fresh := Name.num (Name.str name "_replayedVariant") variants
            if added.contains fresh then throw <| IO.userError s!"Duplicate {fresh}"
            let alt := ConstantInfo.thmInfo { b with name := fresh, all := [fresh] }
            added := added.insert fresh alt
            IO.println s!"Included alternate proof of {name} from {n} as {fresh}."
            variants := variants + 1
            continue
          | _, _ => throw <| IO.userError s!"Inconsistent duplicate {name}"
      added := added.insert name ci
  let (_, state) ← importModulesCore base |>.run
  let env ← finalizeImport state base {} 0 false false (isModule := true)
  for n in env.header.moduleNames do
    if selected.contains n then throw <| IO.userError s!"Target already loaded: {n}"
  IO.println s!"Loaded {names.length} modules with {count} declarations and {added.size - variants} unique names. Extra proof variants: {variants}."
  IO.println s!"External direct imports: {base.size}. Unsafe or partial entries skipped by Lean replay: {skip}."
  (← IO.getStdout).flush
  let mut cross := 0
  let kernel := env.toKernelEnv
  let mut freshDecls := added
  for (name, ci) in added do
    if let some prev := kernel.find? name then
      match prev, ci with
      | .thmInfo a, .thmInfo b =>
        unless a.name == b.name && a.type == b.type &&
            a.levelParams == b.levelParams && a.all == b.all do
          throw <| IO.userError s!"Imported theorem type differs for {name}"
        let fresh := Name.num (Name.str name "_replayedAcrossBatches") cross
        if freshDecls.contains fresh || (kernel.find? fresh).isSome then
          throw <| IO.userError s!"Duplicate generated name {fresh}"
        let alt := ConstantInfo.thmInfo { b with name := fresh, all := [fresh] }
        freshDecls := (freshDecls.erase name).insert fresh alt
        IO.println s!"Rechecked shared theorem {name} as {fresh}."
        cross := cross + 1
      | _, _ => throw <| IO.userError s!"Duplicate with prior batch: {name}"
  unless freshDecls.size == added.size do throw <| IO.userError "Incorrect batch size"
  IO.println s!"Repeated theorem names across the boundary: {cross}."
  (← IO.getStdout).flush
  let checked ← kernel.replay freshDecls
  for (n, ci) in freshDecls do
    unless ci.isPartial || ci.isUnsafe do
      if (checked.find? n).isNone then throw <| IO.userError s!"Missing declaration: {n}"
  IO.println "Kernel replay succeeded."
