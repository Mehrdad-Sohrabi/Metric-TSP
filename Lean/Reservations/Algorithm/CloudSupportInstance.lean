import CloudSupportRaw
import Deterministic.Choice

/-!
# Cost transfer for the actual list returned by the polynomial-time solver

The full-support solver is invoked on the *same* matrix with a new list of
nonloop entries. A zero objective is handled entirely by the fallback tour.
-/
namespace Reservations.Paper.Spread
open Finset MetricTSP Manuscript.FullSupport
set_option maxHeartbeats 1100000

def Scores (score : Packed → ℚ) : Prop :=
  ∀ {n : ℕ} (d : Prices n), Metric d → ∀ a : List ℚ, a.length = (edgePairs n).length →
    (score (input d,a) : ℝ) = TSPGap.lpCost (realCost d) (edgeVec n a)

/-- Only nonloop coordinates occur in the binary edge list. -/
def PositiveGuarantee (next : Packed → List ℕ) : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ d : Prices n, Metric d → ∀ a : List ℚ,
    a.length = (edgePairs n).length → IsHeldKarpFeasible (edgeVec n a) →
    (∀ e, ¬ e.IsDiag → 0 < edgeVec n a e) →
    0 < TSPGap.lpCost (realCost d) (edgeVec n a) →
    ∃ ht : IsTour n (next (input d,a)),
      cycleCost d ht ≤ uniform * TSPGap.lpCost (realCost d) (edgeVec n a)

variable {score : Packed → ℚ} {next : Packed → List ℕ}
  {n : ℕ} {a : List ℚ} {d : Prices n}
  (cuts : ∀ S : Finset (Fin n), TSPGap.cutEdges S = cut (completeEdges (Fin n)) S)

theorem table_size (d : Prices n) : (table d).length = n*n := by
  simp only [table, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

theorem real_metric_cost (hd : Metric d) : TSPGap.IsMetric (realCost d) := by
  refine ⟨fun e => Rat.cast_nonneg.mpr (hd.nonneg e), ?_⟩
  intro i j k
  unfold realCost
  exact_mod_cast hd.triangle i j k

include cuts in
theorem array_valid :
    edgeVec n a ∈ TSPGap.subtourLP n ↔ IsHeldKarpFeasible (edgeVec n a) := by
  simp only [TSPGap.subtourLP,Set.mem_ofPred_eq,TSPGap.cutSum,cuts,IsHeldKarpFeasible]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1,fun _ he => edgeVec_of_isDiag n a he⟩,
    fun h => ⟨h.2.2.1,h.1,h.2.1⟩⟩

theorem valid_ready (hs : Scores score) (hn : 3 ≤ n) (hd : Metric d)
    (hl : a.length = (edgePairs n).length) :
    ready score (input d,a) ↔ 0 < TSPGap.lpCost (realCost d) (edgeVec n a) :=
  ready_iff score (table_size d) (hs d hd) hn (real_metric_cost hd) hl

include cuts in
theorem supplied_spec (hs : Scores score) (hn : 3 ≤ n) (hd : Metric d)
    (hl : a.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n a))
    (hp : 0 < TSPGap.lpCost (realCost d) (edgeVec n a)) :
    let b := (prepare score (input d,a)).2
    b.length = (edgePairs n).length ∧ IsHeldKarpFeasible (edgeVec n b) ∧
    (∀ e, ¬ e.IsDiag → 0 < edgeVec n b e) ∧
    0 < TSPGap.lpCost (realCost d) (edgeVec n b) ∧
    TSPGap.lpCost (realCost d) (edgeVec n b) ≤
      (1+(radius:ℝ))*TSPGap.lpCost (realCost d) (edgeVec n a) := by
  obtain ⟨len,feas,h⟩ := prepared_spec score (table_size d) (hs d hd) hn
    (real_metric_cost hd) hl ((array_valid cuts).mpr hx) hp
  exact ⟨len,(array_valid cuts).mp feas,h⟩

include cuts in
theorem supplied_delivers (hs : Scores score) (solves : PositiveGuarantee next)
    (fallback : MatrixInput → List ℕ) (hfall : IsTour n (fallback (input d)))
    (hn : 3 ≤ n) (hd : Metric d) (hl : a.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n a)) :
    Delivers d (edgeVec n a) (dispatch score next fallback (input d,a)) := by
  have hm := real_metric_cost hd
  have cost : TSPGap.lpCost (realCost d) (edgeVec n a) = lpCost (realCost d) (edgeVec n a) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [dispatch]
  split <;> rename_i ok
  · have hp := (valid_ready hs hn hd hl).mp ok
    obtain ⟨len,feas,pos,hp',bound⟩ := supplied_spec cuts hs hn hd hl hx hp
    let q := prepare score (input d,a)
    have hq : q = (input d,q.2) := Prod.ext (same_matrix score _) rfl
    obtain ⟨ht,h⟩ := solves hn d hd _ len feas pos hp'
    change Delivers d (edgeVec n a) (next q)
    rw [hq]
    have hcost := transfer hp bound h
    refine ⟨ht,?_⟩
    rw [←cost]
    exact ⟨hcost.le,fun _ => hcost⟩
  · have hp := mt (valid_ready hs hn hd hl).mpr ok
    have hz : lpCost (realCost d) (edgeVec n a) = 0 :=
      cost.symm.trans (le_antisymm (le_of_not_gt hp) (lp_nn hm ((array_valid cuts).mpr hx)))
    have hzero : cycleCost d hfall = 0 := by
      refine sum_eq_zero fun e _ => ?_
      induction e using Sym2.ind with
      | _ i j =>
        have hdiag : realCost d s(i,i) = 0 := by simp [realCost,hd.diag]
        exact zero_metric ⟨hm.nonneg,hm.triangle⟩ hx hz hdiag
    exact ⟨hfall,by simp [Bound,hzero,hz]⟩

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.supplied_delivers
