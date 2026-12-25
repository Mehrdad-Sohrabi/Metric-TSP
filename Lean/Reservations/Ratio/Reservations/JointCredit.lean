import Reservations.ClearSite

/-!
# The two simultaneous charges on unused components
We may retain all skipped excess by itself, or retain the combination
with the clipped integral after subtracting its overlap. Each estimate
holds for the same priority tree and the same list.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Grid Column
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    (P : Schedules d hx) {w : ℝ → ℝ}

def joint (hc : IsMetric c) := (ds:ℝ)*skippedExcess hc x d.u/2 +
  max 0 (P.capBonus hc - (ds:ℝ)*Ucap hc x d.u/2)

theorem credit_bound (hc : IsMetric c)
    (hw : ∀ t ∈ P.complete hc, 0 ≤ w t)
    (h0 : ∀ t ∈ P.complete hc, t ≤ 0 → w t = 0)
    (hs : ∀ s ∈ P.complete hc,
    (∑ t ∈ P.complete hc, if t ≤ s then w t else 0) = d.compress s) :
    P.joint hc ≤ ∑ t ∈ P.complete hc, w t * (P.clearPrice t / 2) := by
  have sub : P.points ⊆ P.complete hc := subset_union_left
  have ge : levels c ⊆ P.complete hc :=
    subset_trans (subset_trans subset_union_left subset_union_left) sub
  simp only [← mul_div_assoc,← sum_div,joint,add_max]
  apply max_le
  · rw [add_zero,skippedExcess,← P.integrated_clear hc hs]
    refine div_le_div_of_nonneg_right (sum_le_sum fun t ht => ?_) (by norm_num)
    by_cases hp : 0 < t
    · exact mul_le_mul_of_nonneg_left (P.cleared_all hc hp) (hw _ ht)
    simp only [h0 _ ht (le_of_not_gt hp),zero_mul,le_refl]
  · have h (t) (ht : t ∈ P.complete hc) :
        w t * ((∑ U ∈ unchanged d hc t, residualCell x U) +
          (truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ))) ≤ w t * P.clearPrice t := by
      by_cases hp : 0 < t
      · exact mul_le_mul_of_nonneg_left (P.cleared_plus hc hp) (hw _ ht)
      simp only [h0 _ ht (le_of_not_gt hp),zero_mul,le_refl]
    have h' := sum_le_sum h
    simp only [mul_add,sum_add_distrib,mul_sub,sum_sub_distrib] at h'
    rw [P.integrated_clear hc hs,integrate_caps hc x d ge hs,P.lost_on sub hs] at h'
    have row : (∑ U ∈ members c, skipped hc d.u U * residualCell x U) =
        skippedExcess hc x d.u - Ucap hc x d.u := by
      simp only [residualCell,mul_sub,sum_sub_distrib,skippedExcess,Ucap]
    rw [row] at h'
    unfold capBonus
    linarith only [h']

end Reservations.Bands.Schedules
