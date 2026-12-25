import Reservations.JointCredit

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {t : ℝ} {w : ℝ → ℝ}

namespace Realized
variable (Q : Realized P T)

theorem integrated_joint (hc : IsMetric c) (hT : Greedy P.priorityKey T) :
    (∑ e ∈ T, d.compress (c e)) + P.joint hc ≤ lpCost (fun e => d.compress (c e)) x + ∑ i, Q.debit i := by
  have sub : P.points ⊆ P.complete hc := subset_union_left
  obtain ⟨w,hw,h0,hs⟩ := d.weights _ (P.complete_nn hc)
  have htree := d.layer_exchange (c := c) hs
    (fun _ h => sub <| P.edge_point (subset_edgeFinset_of_isSpanningTree hT.tree h)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htree
  have hlp := d.layer_exchange (c := c) hs (fun _ h => sub <| P.edge_point h) x
  have hh (t : ℝ) (ht : t ∈ P.complete hc) :
      w t * (T.filter (fun e => t ≤ c e)).card +
        w t * (P.clearPrice t / 2) ≤
      w t * ((∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i) := by
    by_cases hp : 0 < t
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (high_count_clear P Q hT hp) (hw t ht)
    · simp only [h0 _ ht (le_of_not_gt hp),zero_mul,add_zero,le_refl]
  have h := sum_le_sum hh
  simp only [mul_add,sum_add_distrib,levelSet] at h
  rw [htree,hlp] at h
  have hsite : (∑ t ∈ P.complete hc, w t * ∑ i ∈ P.active t, Q.charge t i) = ∑ i, Q.debit i := by
    simp_rw [← Q.site_on sub hs]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum]
    congr 1
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsite] at h
  exact (add_le_add le_rfl (P.credit_bound hc hw h0 hs)).trans h

end Realized
end Reservations.Bands.Schedules
