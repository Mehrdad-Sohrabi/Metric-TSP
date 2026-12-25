import Reservations.MarginGrid

/-!
# Integrated price with site, unchanged-cell and cap credits

The tree and subtour calculations retain the complete local slack
and the unused premium. No correction is claimed twice.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T K : Labels n} {t : ℝ} {w : ℝ → ℝ}

namespace Realized
variable (Q : Realized P T)

theorem joint_count (hT : Greedy P.priorityKey T) (ht : 0 < t) :
    ((T.filter fun e => t ≤ c e).card : ℝ) + P.clearPrice t/2 +
      (∑ i ∈ P.active t, Q.ψ t i) ≤
    (∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i := by
  have h := P.threshold_clear hT ht (fun i => Q.charge t i-Q.ψ t i) (by
    intro i _
    unfold ψ
    exact le_of_eq (by ring))
  rw [sum_sub_distrib] at h
  linarith only [h]

theorem joint_integral (hc : IsMetric c) (hT : Greedy P.priorityKey T) :
    (∑ e ∈ T, d.compress (c e)) + P.joint hc + (∑ i, Q.balance i) ≤ lpCost (fun e => d.compress (c e)) x + ∑ i, Q.debit i := by
  have sub : P.points ⊆ P.complete hc := subset_union_left
  obtain ⟨w,hw,h0,hs⟩ := d.weights _ (P.complete_nn hc)
  have htree := d.layer_exchange (c := c) hs
    (fun _ h => sub <| P.edge_point (subset_edgeFinset_of_isSpanningTree hT.tree h)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htree
  have hlp := d.layer_exchange (c := c) hs (fun _ h => sub <| P.edge_point h) x
  have hh (t : ℝ) (ht : t ∈ P.complete hc) :
      w t * (T.filter (fun e => t ≤ c e)).card +
        w t * (P.clearPrice t / 2) + w t * (∑ i ∈ P.active t, Q.ψ t i) ≤
      w t * ((∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i) := by
    by_cases hp : 0 < t
    · rw [← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (Q.joint_count hT hp) (hw t ht)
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
  have cross : (∑ t ∈ P.complete hc, w t * ∑ i ∈ P.active t, Q.ψ t i) = ∑ i, Q.balance i := by
    simp_rw [← Q.balance_on sub hs]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [cross] at h
  exact (add_le_add (add_le_add le_rfl (P.credit_bound hc hw h0 hs)) le_rfl).trans h

theorem joint_price (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    cost (fun e => d.adjusted (c e)) Q.plan.full + P.joint hc + (∑ i, Q.balance i) ≤
    1 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u + ∑ i, Q.debit i := by
  rw [Q.full,Grid.clipping_price hn hc hx unit hK,Grid.defect_price hn hc hx unit hK]
  change (∑ e ∈ T, d.adjusted (c e)) + P.joint hc + (∑ i, Q.balance i) ≤
    1 + (lpCost (fun e => d.adjusted (c e)) x - 1) -
    (Column.u:ℝ) * (lpCost (fun e => d.cumulative (c e)) x - ∑ e ∈ K, d.cumulative (c e)) +
    ∑ i, Q.debit i
  rw [← P.cumulative_eq_tree hc hT hK]
  have he : lpCost (fun e => d.compress (c e)) x =
      lpCost (fun e => d.adjusted (c e)) x - (Column.u:ℝ) * lpCost (fun e => d.cumulative (c e)) x := by
    unfold lpCost compress
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  have h := Q.joint_integral hc hT
  rw [he] at h
  simp only [compress,sum_sub_distrib,← mul_sum] at h
  linarith only [h]

def bonus := ∑ i, (Q.balance i + Q.unspent i)

theorem bonus_nn (hc : IsMetric c) (hT : Greedy P.priorityKey T) : 0 ≤ Q.bonus :=
  sum_nonneg fun i _ => add_nonneg (Q.balance_nonneg hc hT i) (Q.unspent_nonneg i)

theorem joint_tour (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
      ∑ i, Q.gain i - P.joint hc - Q.bonus) := by
  have h := Q.plan.tour hn hc hx (fun e => d.adjusted (c e)) (fun e => d.adjusted_ge _)
  rw [unit] at h
  simp_rw [← Q.exact_gain] at h
  simp only [sum_add_distrib] at h
  refine h.mono ?_
  rw [bonus,sum_add_distrib]
  linarith only [Q.joint_price hn hc unit hK hT]

end Realized
end Reservations.Bands.Schedules
