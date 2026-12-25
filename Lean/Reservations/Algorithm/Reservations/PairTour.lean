import Reservations.PairDefect

/-!
# The full-list comparison of Section 3
All site, graph, prefix, premium and integration conditions are discharged
for a normalized subtour point, any admissible shift and any original MST
represented in Kruskal form.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {P : Schedules d hx} {K T : Labels n}

namespace Realized
variable (Q : Realized P T)

def gain (i : Fin P.m) :=
  P.price i * Incidence.sitePrice (Column.u:ℝ) (Column.ds:ℝ) ratio
    (P.trial i).z (P.excess i) (Q.pairPrice i)

theorem price_count (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    cost (fun e => d.adjusted (c e)) Q.plan.full ≤
    1 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u + ∑ i, Q.debit i := by
  rw [Q.full,Grid.clipping_price hn hc hx unit hK,Grid.defect_price hn hc hx unit hK]
  change (∑ e ∈ T, d.adjusted (c e)) ≤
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
  have h := Q.integrated hc hT
  rw [he] at h
  simp only [compress,sum_sub_distrib,← mul_sum] at h
  linarith only [h]

theorem comparison (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u - ∑ i, Q.gain i) := by
  have hh := Q.price_count hn hc unit hK hT
  have hr := Q.plan.tour_of_high_count hn hc hx unit (fun e => d.adjusted (c e))
    (fun e => d.adjusted_ge _) P.price P.excess Q.pairPrice Q.extra
    (Column.u:ℝ) (Column.ds:ℝ) ratio ((Grid.metricData hn hc hx unit hK).H d.u)
    ((Grid.metricData hn hc hx unit hK).D d.u) Q.covered
  simp_rw [Q.rate] at hr
  exact hr hh

end Realized

theorem full_list (d : Bands c x) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (hK : IsKruskal (-c) K) :
    let P := make d hx
    (∀ R, (P.localPlan R).Full) ∧
    ∃ T, Greedy P.priorityKey T ∧ ∃ Q : Realized P T,
      TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
        (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u - ∑ i, Q.gain i) := by
  let P := make d hx
  obtain ⟨T,hT⟩ := exists_greedy (by omega : 1 ≤ n) P.priorityKey
  obtain ⟨Q⟩ := P.construct hT
  exact ⟨make_full d hx,T,hT,Q,Q.comparison hn hc unit hK hT⟩

end Reservations.Bands.Schedules
