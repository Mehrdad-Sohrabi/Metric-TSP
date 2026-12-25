import Reservations.PathStage
import Reservations.LinkBounds

/-!
# Reindexing actual child costs after all pair removals
The final children of a region are exactly those not charged at a
removal. The price at which they are counted is their arrival price.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx)

theorem final_bill (hc : IsMetric c) (f : Piece n → ℝ) :
    Grid.bill hc d.u P.removals f =
      ∑ R : d.Region, R.price * ∑ U ∈ (P.localPlan R).final, f U := by
  have h := Grid.active_sum hc (Grid.shift_ok d) P.removals f
  rw [P.sum_removed hc,← Grid.sum_children hc d f] at h
  have hp : (∑ i, P.price i * (f (P.U i)+f (P.V i))) =
      ∑ R, ∑ s ∈ (P.localPlan R).steps, R.price * (f s.U+f s.V) :=
    P.by_region (fun R s => R.price*(f s.U+f s.V))
  rw [hp] at h
  unfold Grid.bill
  apply add_right_cancel (b := ∑ R, ∑ s ∈ (P.localPlan R).steps, R.price * (f s.U+f s.V))
  rw [h,← sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  rw [← mul_sum,(P.localPlan R).decompose f,mul_add,← mul_sum]

def atFinal (f : d.Region → Piece n → ℝ) (U : Piece n) :=
  ∑ R : d.Region, if U ∈ (P.localPlan R).final then f R U else 0

theorem atFinal_eq (f : d.Region → Piece n → ℝ) {R : d.Region} {U : Piece n}
    (h : U ∈ (P.localPlan R).final) : P.atFinal f U = f R U := by
  rw [atFinal,sum_eq_single_of_mem R (mem_univ _),ite_eq_left h]
  intro S _ hn
  exact ite_eq_right fun hh =>
    hn (Grid.child_unique ((P.localPlan S).final_sub hh) ((P.localPlan R).final_sub h))

theorem atFinal_bill (hc : IsMetric c) (f : d.Region → Piece n → ℝ) :
    Grid.bill hc d.u P.removals (P.atFinal f) =
      ∑ R : d.Region, R.price * ∑ U ∈ (P.localPlan R).final, f R U := by
  rw [P.final_bill hc]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (sum_congr rfl fun _ hu => P.atFinal_eq f hu)

end Reservations.Bands.Schedules
