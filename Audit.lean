import RecursiveTSP
import Lean

/-! Check each declaration from each project module. Include private
lemmas and generated declarations, and follow dependencies into imports. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  let mut axioms : NameSet := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := mods[idx.toNat]!
      if modName.getRoot == `RecursiveTSP then
        for ax in ← collectAxioms name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{name} depends on {ax}"
          axioms := axioms.insert ax
        count := count + 1
        modules := modules.insert modName
  unless modules.contains `RecursiveTSP.Main do throwError "Main was not checked"
  unless modules.contains `RecursiveTSP.Standard do throwError "Standard was not checked"
  logInfo m!"Verified {count} declarations in {modules.toList.length} modules."
  logInfo m!"Axioms used by the project: {axioms.toList}"

#check @RecursiveTSP.subtour_integrality_ratio
#print axioms RecursiveTSP.subtour_integrality_ratio
#print axioms RecursiveTSP.bounded_subtour_ratio
#print axioms RecursiveTSP.explicit_subtour_bound
#print axioms RecursiveTSP.tour_at_lp_optimum
#print axioms RecursiveTSP.one_le_integralityRatio
#print axioms RecursiveTSP.lpOpt_eq_bounded
#print axioms RecursiveTSP.lpOpt_attained
#print axioms RecursiveTSP.tourOpt_attained
#print axioms RecursiveTSP.local_decomposition
#print axioms RecursiveTSP.boundary_representation
#print axioms RecursiveTSP.clean_shore_routing
#print axioms RecursiveTSP.Classification.peak_control
#print axioms RecursiveTSP.Classification.partner_routing
