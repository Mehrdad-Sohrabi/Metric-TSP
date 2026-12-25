import Reservations.CloudRatioFinal
import Lean

/- Project module names are passed in a UTF-8 file with one name per line.
   Prefix this file with imports for the modules after a source build. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM do
  let some src ← IO.getEnv "LEAN_AUDIT_MODULES" | throwError "Missing module list"
  let some dest ← IO.getEnv "LEAN_AUDIT_OUTPUT" | throwError "Missing output path"
  let env ← getEnv
  let mut modules : NameSet := {}
  for s in (← IO.FS.lines src) do
    unless s.isEmpty do modules := modules.insert s.toName
  if modules.isEmpty then throwError "Empty module list"
  let file ← IO.FS.Handle.mk dest .write
  let mut total : Nat := 0
  let mut flagged : Nat := 0
  for mod in modules.toArray.qsort Name.lt do
    let some i := env.getModuleIdx? mod | throwError "Not imported: {mod}"
    let data := env.header.moduleData[i.toNat]!
    file.putStrLn (Json.mkObj [("module", toJson mod.toString), ("kind", toJson "module"),
      ("imports", toJson (data.imports.map (·.module.toString)))]).compress
    for ci in data.constants do
      let n := ci.name
      let kind := if ci.isTheorem then "theorem" else if ci.isAxiom then "axiom" else "other"
      let ax ← collectAxioms n
      let bad := ax.filter fun a => !([ ``propext, ``Classical.choice, ``Quot.sound ] : List Name).contains a
      if ci.isTheorem then total := total + 1
      if !bad.isEmpty then flagged := flagged + 1
      let deps := ci.type.getUsedConstants ++ ((ci.value? true).map Expr.getUsedConstants).getD #[]
      let mut localDeps : NameSet := {}
      for d in deps do
        if let some j := env.getModuleIdxFor? d then
          if modules.contains env.header.moduleNames[j.toNat]! then
            localDeps := localDeps.insert d
      let loc ← findDeclarationRanges? n
      file.putStrLn (Json.mkObj [("module", toJson mod.toString), ("kind", toJson kind),
        ("name", toJson n.toString), ("line", toJson (loc.map (·.range.pos.line))),
        ("private", toJson (isPrivateName n)), ("internal", toJson n.isInternal),
        ("axioms", toJson (ax.map (·.toString))), ("flagged", toJson (bad.map (·.toString))),
        ("dependencies", toJson ((localDeps.toArray.qsort Name.lt).map (·.toString)))]).compress
  file.flush
  logInfo m!"Audited {modules.toArray.size} modules and {total} theorem declarations. {flagged} declarations require review."
  if flagged > 0 then throwError "Found assumptions outside the standard list. See the audit file."
