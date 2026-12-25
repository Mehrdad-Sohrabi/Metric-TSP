import PaperContest
import Reservations.Reduction

/-!
# Applying the final comparison to the cost of the output

The cost variable is the actual price returned by the selection machine,
in original units. No tour optimum occurs in the two inequalities that
are still needed from the remaining procedures.
-/
noncomputable section
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Finset
set_option maxHeartbeats 2400000

/-- Equations of §§14–15. The good shift and the minimum-tree credit
will be supplied by the computations which are already verified. -/
def FinalRows (ε H D residual : ℝ) : Prop :=
  ∃ (w : Reservations.Weights) (F : ℝ), w.sum ≤ 2*H ∧
    Nonempty (Collection.Raw w ε H D residual F) ∧
    3/2 - ε ≤ 2 - (Column.p:ℝ) + Column.debit +
      2*(Column.p:ℝ)*(∫ z in (0:ℝ)..1, Analysis.retention (Column.h0:ℝ) z) +
      (Column.t:ℝ)*F

theorem final_cost {H D residual Δ y L : ℝ} (hp : 0 < L)
    (hs : (Column.Q:ℝ)*H + (Column.P:ℝ)*D - residual <
      (Column.Hrho:ℝ)*((Column.Q:ℝ)*Δ + (Column.P:ℝ)*(Column.u:ℝ)^2/2))
    (hm : Δ ≤ 3/2 - y/L) (rows : FinalRows (3/2-y/L) H D residual) :
    Bound y L := by
  obtain ⟨w,F,h,⟨raw⟩,cover⟩ := rows
  let a : Comparison (3/2-y/L) :=
    ⟨w,Column.peak,Column.peak,Column.peak,Column.peak,H,D,residual,Δ,F,_,
      le_rfl,le_rfl,le_rfl,le_rfl,h,hm,raw.bound,hs.le,Analysis.retention_bound,cover⟩
  apply to_target hp.le
  apply (div_le_iff₀ hp).mp
  have num : (Column.margin:ℝ) = 4350669 / 43317200000 := by
    norm_num [Column.margin,Column.lower,Column.upper]
  unfold margin
  linarith only [a.normalized.1,num]

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {z : ℚ}
    {K : Prim.Links n}

theorem minimum_tree_row (hn : 3 ≤ n) (hc : Metric c)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (hz : 0 < z)
    (hL : (z:ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs))
    (hK : TSPGap.IsKruskal (-(realCost (divided c z))) K)
    (hb : IsTour n (bothSolve (input c,xs))) {y : ℝ} (hy : y ≤ cycleCost c hb) :
    1 - (∑ e ∈ K, realCost (divided c z) e) ≤ 3/2 - y/TSPGap.lpCost (realCost c) (edgeVec n xs) := by
  obtain ⟨ht,h⟩ := Christofides.comparative hn hc (Near.feasible_gap hx)
  obtain ⟨_,hm⟩ := Price.select_spec hn hc (bothTrials (input c,xs))
  have hle := hy.trans ((hm _ (List.mem_cons_self ..) ht).trans (h K hK.1.2.2))
  have hs : (∑ e ∈ K, realCost (divided c z) e) = (∑ e ∈ K, realCost c e) / (z:ℝ) := by
    simp only [realCost,divided,Rat.cast_div,← Finset.sum_div]
  rw [hs,← hL]
  rw [← hL] at hle
  have hd := div_le_div_of_nonneg_right hle (Rat.cast_pos.mpr hz).le
  rw [add_div,div_right_comm (z:ℝ) 2 (z:ℝ),div_self (Rat.cast_pos.mpr hz).ne'] at hd
  linarith only [hd]

end Reservations.Paper
