import Reservations.SpokePrefixMargin
import Reservations.SpokeBands
import Reservations.JointMargins

/-!
# Integrating reached-piece margins in the ordinary full list

The finite layer set may be refined freely, in particular with the two
endpoints for each selected spoke level. The retained credit at a price is
computed after removing site endpoints and before billing new spokes.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T K : Labels n} {t : ℝ} {w : ℝ → ℝ}

namespace Realized
variable (Q : Realized P T)

variable {S : Finset ℝ} {credit : ℝ → ℝ}
    (sub : P.points ⊆ S)
    (hw : ∀ t ∈ S, 0 ≤ w t)
    (h0 : ∀ t ∈ S, t ≤ 0 → w t = 0)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    (havePieces : ∀ t ∈ S, 0 < t → ∃ 𝒦 O,
      P.PrefixPieces T t 𝒦 O ∧ credit t ≤ prefixRent c x t 𝒦 O)

include sub hw h0 hs havePieces
theorem integrated_pieces (hT : Greedy P.priorityKey T) :
    (∑ e ∈ T, d.compress (c e)) + (∑ t ∈ S, w t * credit t) + (∑ i, Q.balance i) ≤
      lpCost (fun e => d.compress (c e)) x + ∑ i, Q.debit i := by
  have htree := d.layer_exchange (c := c) hs
    (fun _ h => sub <| P.edge_point (subset_edgeFinset_of_isSpanningTree hT.tree h)) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htree
  have hlp := d.layer_exchange (c := c) hs (fun _ h => sub <| P.edge_point h) x
  have hh (t : ℝ) (ht : t ∈ S) :
      w t * (T.filter (fun e => t ≤ c e)).card +
        w t * (credit t) + w t * (∑ i ∈ P.active t, Q.ψ t i) ≤
      w t * ((∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i) := by
    by_cases hp : 0 < t
    · rw [← mul_add,← mul_add]
      obtain ⟨𝒦,O,H,Hle⟩ := havePieces t ht hp
      exact mul_le_mul_of_nonneg_left
        ((add_le_add (add_le_add le_rfl Hle) le_rfl).trans (Q.margin_pieces hT hp H)) (hw t ht)
    · simp only [h0 _ ht (le_of_not_gt hp),zero_mul,add_zero,le_refl]
  have h := sum_le_sum hh
  simp only [mul_add,sum_add_distrib,levelSet] at h
  rw [htree,hlp] at h
  have hsite : (∑ t ∈ S, w t * ∑ i ∈ P.active t, Q.charge t i) = ∑ i, Q.debit i := by
    simp_rw [← Q.site_on sub hs]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum]
    congr 1
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsite] at h
  have cross : (∑ t ∈ S, w t * ∑ i ∈ P.active t, Q.ψ t i) = ∑ i, Q.balance i := by
    simp_rw [← Q.balance_on sub hs]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [cross] at h
  exact h

theorem price_with_pieces (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K) (hT : Greedy P.priorityKey T) :
    cost (fun e => d.adjusted (c e)) Q.plan.full + (∑ t ∈ S, w t * credit t) + (∑ i, Q.balance i) ≤
    1 + (Grid.metricData hn hc hx unit hK).D d.u -
      (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u + ∑ i, Q.debit i := by
  rw [Q.full,Grid.clipping_price hn hc hx unit hK,Grid.defect_price hn hc hx unit hK]
  change (∑ e ∈ T, d.adjusted (c e)) + (∑ t ∈ S, w t * credit t) + (∑ i, Q.balance i) ≤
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
  have h := Q.integrated_pieces sub hw h0 hs havePieces hT
  rw [he] at h
  simp only [compress,sum_sub_distrib,← mul_sum] at h
  linarith only [h]

end Realized

end Reservations.Bands.Schedules
