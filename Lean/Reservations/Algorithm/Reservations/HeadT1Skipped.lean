import Reservations.HeadT1Gap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The nonmixed regional and skipped costs in Proposition head:sum
The same prices apply to all cells, including those removed at a site.
The latter charges are transferred to that site exactly once.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules Assembly
open Exterior.Controls.Region (phiBill)
open scoped Classical
set_option maxHeartbeats 3600000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)

theorem regional_all :
    (∑ U ∈ members c, arrival hc d.u U * ((chi:ℝ)*regional (Grid.excess x U))) ≤
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      atSites L (memberCharge L) := by
  rw [← active_sum hc (shift_ok d) L.removals (fun U => (chi:ℝ)*regional (Grid.excess x U)),
    L.sum_removed hc]
  apply add_le_add
  · refine sum_le_sum fun U hU => ?_
    obtain ⟨h,_,ha⟩ := mem_filter.mp hU
    exact mul_le_mul_of_nonneg_left (regional_exterior (Grid.excess_nn hx h)) ha.le
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
      (show 0 ≤ L.price i from (d.positive (L.site i).level).le)
    unfold memberCharge
    rw [mul_add]
    exact add_le_add (regional_site (Grid.excess_nn hx (Grid.child_info hc _ (L.U_mem i)).1))
      (regional_site (Grid.excess_nn hx (Grid.child_info hc _ (L.V_mem i)).1))

theorem paper_gap :
    (Column.cQ:ℝ)*L.paperTotal + gaps hc x d.u ≤
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U) +
        Child.tollTerm (Grid.excess x U)) +
      atSites L (memberCharge L) +
      (Ggap:ℝ)*skippedExcess hc x d.u +
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*L.smallPart R := by
  have hp := grid_gap hc d hx
  have hs := regional_all hc L
  have ht := L.tolls_fit_all hc
  have hb : Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U) +
      Child.tollTerm (Grid.excess x U)) =
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U)) := by
    unfold Grid.bill
    rw [← sum_add_distrib]
    exact sum_congr rfl fun U _ => by ring
  have hsum : (Column.cQ:ℝ)*L.paperTotal =
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*phiBill (Grid.excess x R.P) +
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*L.tollPart R +
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*L.smallPart R := by
    unfold paperTotal paperBill
    simp only [childToll_split]
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun R _ => by ring
  rw [hsum,hb]
  linarith only [hp,hs,ht]

end Reservations.Laminar.HeadT1
