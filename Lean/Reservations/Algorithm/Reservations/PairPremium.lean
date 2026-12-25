import Reservations.HighLinks
import Reservations.SiteSum

/-!
# Fixed premiums of the actual removed pairs

Children at one merge determine the charge even if the label itself costs
more than the upper threshold. Each label can be charged to only one pair.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Bands.Schedules
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable (L : D.Schedules hx) {T : Finset (Label n)} {e : Label n}

def pairLabels (i : Fin L.m) := betweenEdges (L.U i) (L.V i)
def labelPrice (c : Vec n) (s : ℝ) (e : Label n) := basePrice s (meetPrice c e)
def mass (x : Vec n) (e : Label n) := if e ∈ edgeFinset n then x e else 0

theorem unit_price (hc : IsMetric c) {i : Fin L.m} (h : e ∈ pairLabels L i) :
    labelPrice c D.u e = L.price i :=
  sibling_merge hc (L.U_mem i) (L.V_mem i) (L.avail i).adj.ne h

theorem label_off {i : Fin L.m} (h : e ∈ pairLabels L i) : e ∈ edgeFinset n :=
  off_label (Bands.Region.Step.disjoint_uv (L.avail i)) h

theorem earlier {i j : Fin L.m} (hc : IsMetric c) (lt : i < j)
    (h : e ∈ pairLabels L i) (h' : e ∈ pairLabels L j) : False := by
  have eq := (unit_price L hc h).symm.trans (unit_price L hc h')
  have lev : (L.site i).level = (L.site j).level := D.strict_price.injective eq
  have sep := L.later_disjoint lt lev (mem_insert_self (L.U j) {L.V j})
  obtain ⟨v,hv,w,hw,rfl⟩ := (mem_filter.mp h).2
  rcases mem_betweenEdges_pair.mp h' with h'|h'
  · exact disjoint_left.mp sep (L.U_live i hv) h'.1
  · exact disjoint_left.mp sep (L.V_live i hw) h'.1

theorem distinct_pairs (hc : IsMetric c) :
    (↑(univ : Finset (Fin L.m)) : Set (Fin L.m)).PairwiseDisjoint (pairLabels L) := by
  intro i _ j _ ne
  refine disjoint_left.mpr fun e h h' => ?_
  rcases ne.lt_or_gt with a|a
  · exact earlier L hc a h h'
  · exact earlier L hc a h' h

theorem weighted_mass (g : Vec n) :
    ∑ e, mass x e * g e = lpCost g x := by
  unfold mass lpCost
  simp_rw [ite_mul,zero_mul,mul_comm (x _)]
  rw [← sum_filter]
  simp

variable {L} (W : Realized L T)

theorem pair_premium (hc : IsMetric c) (i : Fin L.m) :
    L.price i * W.fixedLabel i ≤
    ∑ e ∈ pairLabels L i, mass x e * (c e - labelPrice c D.u e) := by
  have eq : (L.trial i).x = ∑ e ∈ pairLabels L i, x e := (L.trial_eq i).1
  have hp : 0 < L.price i := D.positive _
  have π : L.price i * W.rawPrice i = c (W.plan.a i) - L.price i := by
    rw [Realized.rawPrice,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]
  rw [Realized.fixedLabel,mul_left_comm,π,eq,sum_mul]
  refine sum_le_sum fun e h => ?_
  rw [mass,ite_eq_left (label_off L h),unit_price L hc h]
  exact mul_le_mul_of_nonneg_left (sub_le_sub ((W.mate i).2.2 e h) le_rfl) (hx.1 e)

theorem fixed_premium (hc : IsMetric c) (taken : Vec n)
    (ht : ∀ e, taken e ≤ mass x e)
    (free : ∀ i, ∀ e ∈ pairLabels L i, taken e = 0)
    (diag : ∀ e, 0 ≤ taken e) :
    atSites L W.fixedLabel ≤
      ∑ e, (mass x e - taken e)*(c e - labelPrice c D.u e) := by
  let cost := fun e => (mass x e - taken e)*(c e - labelPrice c D.u e)
  let S := univ.biUnion (pairLabels L)
  calc
    _ ≤ ∑ e ∈ S, cost e := by
      unfold S
      rw [sum_biUnion (distinct_pairs L hc)]
      refine sum_le_sum fun i _ => (pair_premium W hc i).trans_eq ?_
      refine sum_congr rfl fun e he => ?_
      unfold cost
      rw [free i e he,sub_zero]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ S) fun e _ _ => ?_
      by_cases h : e ∈ edgeFinset n
      · exact mul_nonneg (sub_nonneg.mpr (ht e)) (sub_nonneg.mpr
          ((base_bounds (shift_ok D) (meet_nn hc h)).1.trans (meet_le c h)))
      · have he : mass x e = 0 := ite_eq_right h
        have hz := le_antisymm ((ht e).trans_eq he) (diag e)
        simp [cost,hz,he]

end Reservations.Grid
