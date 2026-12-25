import Lean
/- Inspect the dependency path of a single supplied theorem. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `RecursiveTSP}] {} 0
  let mut todo := #[`RecursiveTSP.metric_tsp_tour_bound]
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut external : NameSet := {}
  let mut localDecls := 0
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"Missing: {n}"
    seen := seen.insert n
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Not safe: {n}"
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `RecursiveTSP then
        modules := modules.insert m
        localDecls := localDecls + 1
      if m.getRoot == `TSPGap then external := external.insert m
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
    if let .inductInfo v := ci then
      for i in v.all do
        if !seen.contains i then todo := todo.push i
  IO.println s!"Dependencies of RecursiveTSP.metric_tsp_tour_bound including the theorem itself"
  IO.println s!"Project declarations: {localDecls} in {modules.toList.length} modules"
  IO.println s!"TSPGap modules used: {external.toList.length}"
  for n in #[`RecursiveTSP.rounding_of_local, `RecursiveTSP.local_decomposition, `RecursiveTSP.boundary_representation,
             `RecursiveTSP.clean_shore_routing, `RecursiveTSP.Classification.peak_control,
             `RecursiveTSP.Classification.partner_routing, `RecursiveTSP.hard_or_tour] do
    IO.println s!"{n} in dependency closure: {seen.contains n}"
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `RecursiveTSP && (ci.isUnsafe || ci.isPartial) then
        IO.println s!"Unsafe or partial declaration in project: {n}, in closure: {seen.contains n}"
  for m in (modules.toList.map Name.toString).mergeSort do IO.println m
  for m in (external.toList.map Name.toString).mergeSort do IO.println m
