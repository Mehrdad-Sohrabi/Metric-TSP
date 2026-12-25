import Lean

/-!
Extended check adapted from the supplied Fresh.lean.
Replay the transitive dependency closure of every safe project declaration into an
empty Lean kernel environment. This includes dependencies in TSPGap,
Mathlib and Lean itself. The three permitted axioms are checked directly.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `RecursiveTSP}] {} 0
  let kernel := env.toKernelEnv
  let targets := #[`RecursiveTSP.metric_tsp_tour_bound, `RecursiveTSP.subtour_integrality_ratio]
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `RecursiveTSP then
        if ci.isUnsafe || ci.isPartial then
          unless #[`RecursiveTSP.RouteKind.ctorIdx._impl, `RecursiveTSP.Retention.FarTest.ctorIdx._impl].contains n do
            throw <| IO.userError s!"Unexpected unsafe declaration: {n}"
          IO.println s!"Excluded compiler implementation: {n}"
        else todo := todo.push n
  IO.println s!"Starting from {todo.size} safe names assigned to project modules"
  if todo.size != 4797 then throw <| IO.userError "Unexpected number of project declarations"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  while let some n := todo.back? do
    todo := todo.pop
    if decls.contains n then continue
    let some ci := kernel.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Not a safe declaration: {n}"
    if ci.isAxiom && !permitted.contains n then
      throw <| IO.userError s!"Unpermitted axiom: {n}"
    decls := decls.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !decls.contains dep then todo := todo.push dep
    if let .inductInfo v := ci then
      for ind in v.all do
        if !decls.contains ind then todo := todo.push ind
  IO.println s!"Checking {decls.size} declarations from the transitive proof dependencies."
  for n in permitted do
    if decls.contains n then IO.println s!"Axiom used: {n}"
  let mut projectModules : NameSet := {}
  for (n, _) in decls.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if moduleName.getRoot == `RecursiveTSP then projectModules := projectModules.insert moduleName
  IO.println s!"Project modules with declarations in extended closure: {projectModules.toList.length}"
  let fresh ← mkEmptyEnvironment
  let checked ← fresh.toKernelEnv.replay decls
  for (n, _) in decls.toList do
    if (checked.find? n).isNone then
      throw <| IO.userError s!"Absent from fresh environment: {n}"
  for n in targets do
    let some (.thmInfo v) := checked.find? n | throw <| IO.userError s!"Missing theorem {n}"
    let some ci := kernel.find? n | throw <| IO.userError s!"Missing original {n}"
    if v.type != ci.type then throw <| IO.userError s!"Statement changed: {n}"
    IO.println s!"Verified {n}"
  IO.println "Fresh kernel replay succeeded."
