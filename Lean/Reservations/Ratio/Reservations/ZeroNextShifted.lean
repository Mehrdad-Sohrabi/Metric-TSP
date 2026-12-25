import Reservations.ZeroNextStarBudget
/-!
# §13. Reduction of exceptional rows to shifted upper arms

The H* estimate and the unsuccessful matching case are discharged.
Only a residual lower row lying on one of the three shifted
forms in the upper pair of planes needs its price checked.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

def Shifts (Z : D.Family) : Prop :=
  ∀ j M p,Higher D j M p → band D j ≠ .star → fault D j M p → budgetAt Z j

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg ex

theorem residue_of_shifts (s : Shifts Z) : PriceResidue Z where
  star _ _ _ h r := star_budget reg hh hg ex h r
  shifted := s
  unmatched _ _ _ h ns ok := unmatched_rate reg hh hg h ns ok

theorem different_of_shifts (s : Shifts Z) : DifferentRows Z :=
  different_of_residue reg hh hg ex (residue_of_shifts reg hh hg ex s)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.different_of_shifts
