import Reservations.LayersEqual
import Reservations.ExtraThreshold
import Reservations.PairIntegral

/-!
# Integration with the capped component credit of §9
The adjustment keeps the contribution of the untouched components at
each positive threshold. Each active site costs at most two lost caps.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {t : ℝ} {w : ℝ → ℝ}

def capBonus (P : Schedules d hx) (hc : IsMetric c) :=
  Grid.Icap hc x d.u / 2 - (Column.hp:ℝ)*(Column.ds:ℝ)*(∑ i, P.price i)

theorem lost_sum (P : Schedules d hx) (hs : ∀ s ∈ P.points,
    (∑ t ∈ P.points, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ P.points, w t * ∑ _i ∈ P.active t, 2*(Column.hp:ℝ)) =
    2*(Column.hp:ℝ)*(Column.ds:ℝ)*(∑ i, P.price i) := by
  simp only [active,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hl : d.s (P.site i).level ∈ P.points :=
    mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem P.price (mem_univ i)))))
  have hr : d.s ((P.site i).level+1) ∈ P.points :=
    mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ i)))
  have he := d.layer_interval hs hl hr (d.monotone (by omega))
  simp only [mul_ite,mul_zero,price,← d.succ]
  rw [d.compress_width] at he
  rw [mul_assoc,← he,mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> ring

namespace Realized
variable (Q : Realized P T)

theorem high_count_plus (hT : Greedy P.priorityKey T) (ht : 0 < t) :
    ((T.filter fun e => t ≤ c e).card : ℝ) +
      (Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ))/2 ≤
    (∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i :=
  P.threshold_plus hT ht _ fun i _ => Q.local_bill hT t i

theorem cap_sum (P : Schedules d hx) (hc : IsMetric c) (hs : ∀ s ∈ P.points,
    (∑ t ∈ P.points, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ P.points, w t * ((Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ))/2)) =
      P.capBonus hc := by
  have sub : Grid.levels c ⊆ P.points := subset_trans subset_union_left subset_union_left
  simp only [← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib]
  rw [Grid.integrate_caps hc x d sub hs,P.lost_sum hs,capBonus]
  ring
theorem integrated_plus (hc : IsMetric c) (hT : Greedy P.priorityKey T) :
    (∑ e ∈ T, d.compress (c e)) + P.capBonus hc ≤ lpCost (fun e => d.compress (c e)) x + ∑ i, Q.debit i := by
  obtain ⟨w,hw,h0,hs⟩ := d.weights _ (P.nonneg_points hc)
  have htree := d.layer_exchange (c := c) hs
    (fun _ h => P.edge_point (subset_edgeFinset_of_isSpanningTree hT.tree h)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htree
  have hlp := d.layer_exchange (c := c) hs (fun _ h => P.edge_point h) x
  have hh (t : ℝ) (ht : t ∈ P.points) :
      w t * (T.filter (fun e => t ≤ c e)).card +
        w t * ((Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ))/2) ≤
      w t * ((∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i) := by
    by_cases hp : 0 < t
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (Q.high_count_plus hT hp) (hw t ht)
    · simp only [h0 _ ht (le_of_not_gt hp),zero_mul,add_zero,le_refl]
  have h := sum_le_sum hh
  simp only [mul_add,sum_add_distrib,levelSet] at h
  rw [htree,hlp] at h
  have hsite : (∑ t ∈ P.points, w t * ∑ i ∈ P.active t, Q.charge t i) = ∑ i, Q.debit i := by
    simp_rw [← Q.integrate_site hs]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum]
    congr 1
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsite,cap_sum P hc hs] at h
  exact h

end Realized
end Reservations.Bands.Schedules
