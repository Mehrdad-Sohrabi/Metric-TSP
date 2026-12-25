import CloudExteriorPrepareTime
import CloudExteriorSingleSelect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Selecting the single-exit exposure from the shift and its removal archive. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure Paper.Flex Paper.SmallCut Bands.Schedules
open MetricTSP (edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1350000
set_option maxRecDepth 8000

def singleFrom (counter : Counter) (p : Raw) := singles counter (ready p)

variable {n : ℕ} {counter : Counter} {xs costs : List ℚ} {c : Vec (n+1)}
    {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
    {d : Bands c (edgeVec (n+1) xs)} {H : d.Schedules hx}
    {B : List Cluster} {K : Cells}

theorem singleFrom_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (singleFrom counter) rawCode encBits :=
  (singles_time time).comp ready_time

theorem singleFrom_result (spec : Counts counter) (hn : 2 ≤ n)
    (cost : edgeVec (n+1) costs = c) (hc : IsMetric c)
    (unit : lpCost c (edgeVec (n+1) xs) = 1)
    (hb : Clusters d B) (hr : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ H.removals)
    {z : ℝ} (paid : H.Priced z) :
    ∃ o : Outcome n, singleFrom counter ((n,xs),costs,K,B) = responses o ∧
      (z + (Column.precision:ℝ)/2 ≤ 3/2-uniform+Column.precision+
        (Collection.extMultiplier:ℝ)*Grid.missingMass c (edgeVec (n+1) xs) d.u ∨
       H.singleExit o.1 o.2.1 o.2.2 < uniform ∧
        TourAt c (H.singleExit o.1 o.2.1 o.2.2)) := by
  subst c
  exact single_result spec hn hc unit (prepared hb hr) paid

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.singleFrom_time
#print axioms Reservations.Exterior.Code.singleFrom_result
