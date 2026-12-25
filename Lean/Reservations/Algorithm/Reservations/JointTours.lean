import Reservations.JointIntegral
import Reservations.PairPositive

/-! # Full and positive lists with the §9 combined skipped and capped integral -/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {P : Schedules d hx} {K T : Labels n}

namespace Realized
variable (Q : Realized P T)

theorem price_count_joint (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    cost (fun e => d.adjusted (c e)) Q.plan.full ≤
    1 + ((Grid.metricData hn hc hx unit hK).D d.u - P.joint hc) -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u + ∑ i, Q.debit i := by
  rw [Q.full,Grid.clipping_price hn hc hx unit hK,Grid.defect_price hn hc hx unit hK]
  change (∑ e ∈ T, d.adjusted (c e)) ≤
    1 + (lpCost (fun e => d.adjusted (c e)) x - 1 - P.joint hc) -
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
  have h := Q.integrated_joint hc hT
  rw [he] at h
  simp only [compress,sum_sub_distrib,← mul_sum] at h
  linarith only [h]

theorem comparison_joint (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    TourAt c (3/2 + ((Grid.metricData hn hc hx unit hK).D d.u - P.joint hc) -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u - ∑ i, Q.gain i) := by
  have hh := Q.price_count_joint hn hc unit hK hT
  have hr := Q.plan.tour_of_high_count hn hc hx unit (fun e => d.adjusted (c e))
    (fun e => d.adjusted_ge _) P.price P.excess Q.pairPrice Q.extra
    (Column.u:ℝ) (Column.ds:ℝ) ratio ((Grid.metricData hn hc hx unit hK).H d.u)
    (((Grid.metricData hn hc hx unit hK).D d.u - P.joint hc)) Q.covered
  simp_rw [Q.rate] at hr
  exact hr hh

theorem positive_joint (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) :
    TourAt c (3/2 + ((Grid.metricData hn hc hx unit hK).D d.u - P.joint hc) -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
      ∑ i, max 0 (Q.gain i)) := by
  let p (R : d.Region) := ((P.localPlan R).thin _ hx ((P.localPlan R).positive_subset R)).some
  let P' : Schedules d hx := ⟨fun R => (p R).plan⟩
  obtain ⟨A,hA⟩ := exists_greedy (by omega : 1 ≤ n) P'.priorityKey
  obtain ⟨B⟩ := P'.construct hA
  have h : (∑ i, max 0 (Q.gain i)) ≤ ∑ i, B.gain i := by
    simp_rw [Q.step_gain,B.step_gain]
    rw [P.by_region (fun R s => max 0 (R.value s)),P'.by_region (fun R s => R.value s)]
    exact sum_le_sum fun R _ => (P.localPlan R).positive_sum R (p R)
  have ns : (∑ i, P'.price i) ≤ ∑ i, P.price i := by
    unfold price
    rw [P'.by_region (fun R _ => d.s R.level),P.by_region (fun R _ => d.s R.level)]
    refine sum_le_sum fun R _ => ?_
    change (∑ _s ∈ (p R).plan.steps, d.s R.level) ≤ _
    rw [(p R).steps,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans
      (card_le_card ((P.localPlan R).positive_subset R)))) (d.positive R.level).le
  have hb : P.joint hc ≤ P'.joint hc := by
    unfold joint
    apply add_le_add le_rfl
    apply max_le_max le_rfl
    refine sub_le_sub ?_ le_rfl
    unfold capBonus
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ns (by
      norm_num [Column.ds,Column.rho,Column.u,Column.hp]))
  obtain ⟨v,w,hw,he⟩ := B.comparison_joint hn hc unit hK hA
  exact ⟨v,w,hw,he.trans (sub_le_sub (sub_le_sub (add_le_add le_rfl
    (sub_le_sub le_rfl hb)) le_rfl) h)⟩

end Realized
end Reservations.Bands.Schedules
