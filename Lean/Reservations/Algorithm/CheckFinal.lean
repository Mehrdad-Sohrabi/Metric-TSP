import CloudPolynomialFinal
import Lean

/-! Refuse a hidden section parameter or an axiom beyond Lean's standard three. -/
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  for n in [``Reservations.Paper.Spread.polynomial_time_verified,
            ``Reservations.Paper.Spread.supplied_point_verified] do
    let info ← getConstInfo n
    unless info.isTheorem && info.type.isAppOf ``And do
      throwError "The conclusion of {n} is not an unconditional conjunction"
    let ax ← collectAxioms n
    for a in ax do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n}"
    logInfo m!"{n} has no external hypotheses."

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  for n in [``Reservations.Paper.Fair.Search.signedMask_time,
            ``Reservations.Cover.CycleTree.Physical.rational_projection,
            ``Reservations.Paper.Fair.Search.Select.comparison_bound,
            ``Reservations.Paper.DirectedLP.PhysicalData.concrete_verified,
            ``Reservations.Paper.Spread.completeSolver_time] do
    let info ← getConstInfo n
    if info.type.getUsedConstants.contains ``Reservations.Bands.Schedules.Provider then
      throwError "Unexpected schedule argument in {n}"
    logInfo m!"No external schedule parameter for {n}."

#check Reservations.Paper.Spread.polynomial_time_verified
#check Reservations.Paper.Spread.supplied_point_verified
#print axioms Reservations.Paper.Spread.polynomial_time_verified
#print axioms Reservations.Paper.Spread.supplied_point_verified
#print axioms Reservations.Paper.Spread.completeSolver_time
#print axioms Reservations.Cover.CycleTree.Physical.rational_projection
#print axioms Reservations.Paper.Fair.Search.signedMask_time
#print axioms Reservations.Paper.Fair.Search.Select.comparison_bound
#print axioms Reservations.Paper.DirectedLP.PhysicalData.concrete_verified
#print axioms Reservations.Paper.Cable.Mate.branch_spec
#print axioms Reservations.Paper.Cable.Mate.branch_poly
