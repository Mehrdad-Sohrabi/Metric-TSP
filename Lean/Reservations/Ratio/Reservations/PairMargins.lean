import Reservations.CapPair
import Reservations.PairPositive

/-!
# Retaining the local high-count slack in the full pair tour

The site slack is the actual discrepancy of the billing inequality.
The cap argument uses a different part of the rank estimate, so both
can be credited at the same threshold. The exact reservation payment
also retains any premium above the exceptional interval.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1400000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T K : Labels n}

structure Layers (P : Schedules d hx) where
  w : ℝ → ℝ
  positive : ∀ t ∈ P.points, 0 ≤ w t
  at_zero : ∀ t ∈ P.points, t ≤ 0 → w t = 0
  sum_eq : ∀ t ∈ P.points, (∑ s ∈ P.points, if s ≤ t then w s else 0) = d.compress t

def layers (P : Schedules d hx) (hc : IsMetric c) : Layers P := by
  let q := d.weights _ (P.nonneg_points hc)
  exact ⟨q.choose,q.choose_spec.1,q.choose_spec.2.1,q.choose_spec.2.2⟩

namespace Realized
variable (Q : Realized P T)

def ψ (t : ℝ) (i : Fin P.m) :=
  (P.bought T t i).card + P.excess i/2 + Q.charge t i - ∑ e ∈ P.billing t i, x e

theorem ψ_nonneg (hT : Greedy P.priorityKey T) (t : ℝ) (i : Fin P.m) : 0 ≤ Q.ψ t i :=
  sub_nonneg.mpr (Q.local_bill hT t i)

def margin (L : Layers P) (i : Fin P.m) :=
  ∑ t ∈ P.points, L.w t * (if i ∈ P.active t then Q.ψ t i else 0)

theorem margin_nonneg (L : Layers P) (hT : Greedy P.priorityKey T) (i : Fin P.m) :
    0 ≤ Q.margin L i :=
  sum_nonneg fun t ht => mul_nonneg (L.positive t ht) (ite_nonneg (Q.ψ_nonneg hT t i) le_rfl)

def unspent (i : Fin P.m) :=
  Incidence.premium ((1+(Column.u:ℝ))*P.price i) (Q.plan.rate x i)
    (d.adjusted (c (Q.plan.alt i))) (d.adjusted (c (Q.plan.a i)))
    (d.adjusted (c (Q.plan.b i))) - Q.extra i

theorem unspent_nonneg (i : Fin P.m) : 0 ≤ Q.unspent i := sub_nonneg.mpr (Q.covered i)

def supplement (L : Layers P) := ∑ i, (Q.margin L i + Q.unspent i)
theorem supplement_nonneg (L : Layers P) (hT : Greedy P.priorityKey T) :
    0 ≤ Q.supplement L :=
  sum_nonneg fun i _ => add_nonneg (Q.margin_nonneg L hT i) (Q.unspent_nonneg i)

theorem margin_count (hT : Greedy P.priorityKey T) {t : ℝ} (ht : 0 < t) :
    ((T.filter fun e => t ≤ c e).card : ℝ) +
      (Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ))/2 +
      (∑ i ∈ P.active t, Q.ψ t i) ≤
    (∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i := by
  have h := P.threshold_plus hT ht (fun i => Q.charge t i-Q.ψ t i) (by
    intro i _
    unfold ψ
    exact le_of_eq (by ring))
  rw [sum_sub_distrib] at h
  linarith only [h]

theorem integrated_margins (L : Layers P) (hc : IsMetric c) (hT : Greedy P.priorityKey T) :
    (∑ e ∈ T, d.compress (c e)) + P.capBonus hc + (∑ i, Q.margin L i) ≤ lpCost (fun e => d.compress (c e)) x + ∑ i, Q.debit i := by
  have hw := L.positive
  have h0 := L.at_zero
  have hs := L.sum_eq
  have htree := d.layer_exchange (c := c) hs
    (fun _ h => P.edge_point (subset_edgeFinset_of_isSpanningTree hT.tree h)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htree
  have hlp := d.layer_exchange (c := c) hs (fun _ h => P.edge_point h) x
  have hh (t : ℝ) (ht : t ∈ P.points) :
      L.w t * (T.filter (fun e => t ≤ c e)).card +
        L.w t * ((Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ))/2) +
        L.w t * (∑ i ∈ P.active t, Q.ψ t i) ≤
      L.w t * ((∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i) := by
    by_cases hp : 0 < t
    · rw [← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (Q.margin_count hT hp) (hw t ht)
    · simp only [h0 _ ht (le_of_not_gt hp),zero_mul,add_zero,le_refl]
  have h := sum_le_sum hh
  simp only [mul_add,sum_add_distrib,levelSet] at h
  rw [htree,hlp] at h
  have hsite : (∑ t ∈ P.points, L.w t * ∑ i ∈ P.active t, Q.charge t i) = ∑ i, Q.debit i := by
    simp_rw [← Q.integrate_site hs]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum]
    congr 1
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsite,cap_sum P hc hs] at h
  have cross : (∑ t ∈ P.points, L.w t * ∑ i ∈ P.active t, Q.ψ t i) =
        ∑ i, Q.margin L i := by
    unfold margin
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [cross] at h
  exact h

theorem margin_price (L : Layers P) (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    cost (fun e => d.adjusted (c e)) Q.plan.full + P.capBonus hc + (∑ i, Q.margin L i) ≤
    1 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u + ∑ i, Q.debit i := by
  rw [Q.full,Grid.clipping_price hn hc hx unit hK,Grid.defect_price hn hc hx unit hK]
  change (∑ e ∈ T, d.adjusted (c e)) + P.capBonus hc + (∑ i, Q.margin L i) ≤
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
  have h := Q.integrated_margins L hc hT
  rw [he] at h
  simp only [compress,sum_sub_distrib,← mul_sum] at h
  linarith only [h]

theorem exact_gain (i : Fin P.m) :
    Q.gain i+Q.debit i+Q.unspent i =
      Incidence.both (Q.plan.rate x i) (d.adjusted (c (Q.plan.alt i)))
        (d.adjusted (c (Q.plan.a i))) (d.adjusted (c (Q.plan.b i))) := by
  unfold gain debit unspent Incidence.sitePrice Incidence.premium
  rw [Q.rate]
  ring

theorem margin_tour (L : Layers P) (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
      ∑ i, Q.gain i - P.capBonus hc - Q.supplement L) := by
  have h := Q.plan.tour hn hc hx (fun e => d.adjusted (c e)) (fun e => d.adjusted_ge _)
  rw [unit] at h
  simp_rw [← Q.exact_gain] at h
  simp only [sum_add_distrib] at h
  refine h.mono ?_
  rw [supplement,sum_add_distrib]
  linarith only [Q.margin_price L hn hc unit hK hT]

end Realized
end Reservations.Bands.Schedules
