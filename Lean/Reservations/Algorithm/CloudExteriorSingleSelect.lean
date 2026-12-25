import CloudExteriorSingleTime
import CloudExteriorProposalSelect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Deterministically expose both root labels and every internal
edge of the single-exit sample. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure Bands.Schedules
open MetricTSP (edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1450000
set_option maxRecDepth 8200

def singles (counter : Counter) : Single → List Bool :=
  select counter Prod.fst (singleMoment counter)

variable {n : ℕ} {counter : Counter} {xs costs : List ℚ} {R : List Line}
    {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
    {d : Bands (edgeVec (n+1) costs) (edgeVec (n+1) xs)}
    {H : d.Schedules hx}

attribute [local irreducible] singleMoment encUnary encList encPair encRat encBits
theorem singles_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (singles counter) singleEnc encBits :=
  select_time time (fst inputEnc (encPair (encList encRat) (encList lineEnc))) (singleMoment_time time)

theorem measured_single (spec : Counts counter) (hn : 2 ≤ n)
    (unit : lpCost (edgeVec (n+1) costs) (edgeVec (n+1) xs) = 1) (prep : Prepared H R) :
    Measured counter (singleMoment counter) ((n,xs),costs,R) xs H.singleExit := by
  unfold Bands.Schedules.singleExit RegionList.objective
  rw [unit]
  exact measured_of_reward spec hn (fun l s a b =>
      singleBonus counter n xs costs l (prefixEvent n a b s) a b R)
    (fun l s => by unfold singleMoment; rfl) _ (fun l s a b =>
      prep.single_eq spec hn l (prefixEvent n (code a.val) (code b.val) s) a b)

theorem single_result (spec : Counts counter) (hn : 2 ≤ n)
    (hc : IsMetric (edgeVec (n+1) costs))
    (unit : lpCost (edgeVec (n+1) costs) (edgeVec (n+1) xs) = 1)
    (prep : Prepared H R) {z : ℝ} (paid : H.Priced z) :
    ∃ o : Outcome n, singles counter ((n,xs),costs,R) = responses o ∧
      (z + (Column.precision:ℝ)/2 ≤ 3/2-uniform+Column.precision+
        (Collection.extMultiplier:ℝ)*Grid.missingMass (edgeVec (n+1) costs) (edgeVec (n+1) xs) d.u ∨
       H.singleExit o.1 o.2.1 o.2.2 < uniform ∧
        TourAt (edgeVec (n+1) costs) (H.singleExit o.1 o.2.1 o.2.2)) :=
  single_alternative (data:=Prod.fst) hn hx rfl spec hc unit H
    (measured_single spec hn unit prep) paid

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.singles_time
#print axioms Reservations.Exterior.Code.single_result
