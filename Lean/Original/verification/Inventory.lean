import Lean
/- Compare the exact sets counted by the supplied Audit.lean and Replay.lean. -/
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let some (root, _) := (← readModuleDataParts #[← findOLean `RecursiveTSP])[0]? |
    throw <| IO.userError "Missing root module"
  let mut replay : NameSet := {}
  let mut omitted : NameSet := {}
  let mut raw : NameSet := {}
  for imp in root.imports do
    if imp.module == `Init then continue
    let some (part, _) := (← readModuleDataParts #[← findOLean imp.module])[0]? |
      throw <| IO.userError "Missing module"
    for name in part.constNames, ci in part.constants do
      if raw.contains name then IO.println s!"Repeated declaration: {name}"
      raw := raw.insert name
      if name != ci.name then IO.println s!"Name discrepancy: {name} / {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        omitted := omitted.insert name
        IO.println s!"Skipped in Replay: {name} in {imp.module} unsafe={ci.isUnsafe} partial={ci.isPartial}"
      else replay := replay.insert name
  let env ← importModules #[{module := `RecursiveTSP}] {} 0
  let mut audited : NameSet := {}
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `RecursiveTSP then audited := audited.insert n
  IO.println s!"Unique names in project module data: {raw.toList.length}"
  IO.println s!"Eligible for Replay: {replay.toList.length}"
  IO.println s!"Skipped as unsafe or partial: {omitted.toList.length}"
  IO.println s!"Names attributed to project by imported environment: {audited.toList.length}"
  for n in raw.toList do
    if !audited.contains n then
      if let some idx := env.getModuleIdxFor? n then
        IO.println s!"In module data but attributed to {env.header.moduleNames[idx.toNat]!}: {n}"
      else IO.println s!"In module data but not attributed to project: {n}"
  for n in audited.toList do
    if !raw.contains n then IO.println s!"In imported project but absent from module data: {n}"
