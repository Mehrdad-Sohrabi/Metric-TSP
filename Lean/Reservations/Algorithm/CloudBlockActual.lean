import CloudBlockPhysical
import CloudJointSoftTimed
import CloudKeepCanonical
import CloudFlexSource

/-! # The path calculation, with all local rules instantiated -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules
open Assembly Flex Flex.Measure Reservations.Paper.Basis
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option quotPrecheck false

def pathCandidates : More := pathOnly (Retail.reduced Retail.soft)

theorem pathCandidates_poly :
    ComputableInPolyTime pathCandidates batchEncoding toursEncoding :=
  by
    letI : Provider := fallback
    exact pathOnly_time _ (Retail.reduced_poly Retail.soft_time) (Retail.reduced_limited Retail.soft_time)

noncomputable section
variable {n : ℕ} {old : Prices (n+1)} {xs : List ℚ} {z : ℚ}
    {d : Bands (realCost (divided old z)) (edgeVec (n+1) xs)}
    {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
    {L : d.Schedules (Near.feasible_gap hx)} {K T : Labels (n+1)} {W : Realized L T}
local notation "c₀" => divided old z
local notation "result₀" => constructForest (input old,xs)
local notation "data₀" => ((((input c₀,(result₀).1.2.2.2.2),xs),n),(result₀).2.1)

attribute [local irreducible] wirePlan batch constructForest pathOnly
theorem pathCandidates_spec [scheduleSource : Provider] (hc : Metric c₀)
    (v : Built d hx (result₀).2) (rx : RationalData (edgeVec (n+1) xs))
    (hn : 3 ≤ n+1) (hs : ((result₀).1.2.2.2.2:ℝ) = d.u)
    (norm : (result₀).1.2.2.1 = input c₀)
    (replay : Execution.mk L T W = Execution.mk v.P v.T v.Q)
    (full : ∀ R, (v.P.localPlan R).Full)
    (ht : IsKruskal (-(realCost c₀)) K)
    (unit : TSPGap.lpCost (realCost c₀) (edgeVec (n+1) xs) = 1)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K, realCost c₀ e)
    (floor : Spread.Floor pathCandidates old xs z) :
    Nonempty (Paid (hx:=hx) hc W rx ht (wirePlan data₀)) := by
  have order : Retail.Ordered v.P := fun P A R G => Sections.canonical (P:=P.search R) (A R) G
  have ready := Retail.soft_ready (metric_gap hc) full order
  change Nonempty (Paid (hx:=hx) hc (Execution.mk L T W).realized rx ht (wirePlan data₀))
  rw [replay]
  exact pay_at hc v rx hn hs norm rfl rfl full (canonical_owner _) (canonical_source _)
    ht unit tight ready Retail.soft_stable order floor

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.pathCandidates_poly
#print axioms Reservations.Paper.Keep.Checked.pathCandidates_spec
