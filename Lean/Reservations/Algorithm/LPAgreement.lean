import Deterministic
import RecursiveTSP.Baseline
import MetricTSP.Cuts.Basic

/-! Identification of undirected cuts, costs and feasible points in the two libraries. -/
namespace Reservations.Near
open MetricTSP Turing Turing.MultiTapeTM

variable {n : ℕ}
abbrev Vec (n : ℕ) := Sym2 (Fin n) → ℝ

lemma cuts_agree (S : Finset (Fin n)) :
    TSPGap.cutEdges S = cut (completeEdges (Fin n)) S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cut, mem_completeEdges_mk, TSPGap.cutEdges, Finset.mem_filter]
    constructor
    · rintro ⟨_, i, hi, j, hj, he⟩
      have hj' := Finset.mem_compl.mp hj
      have hne : i ≠ j := fun h => hj' (h ▸ hi)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hne, Or.inl ⟨hi, hj'⟩⟩
      · exact ⟨hne.symm, Or.inr ⟨hi, hj'⟩⟩
    · rintro ⟨_, ⟨hu,hv⟩ | ⟨hv,hu⟩⟩
      · exact ⟨Finset.mem_univ _, u, hu, v, Finset.mem_compl.mpr hv, rfl⟩
      · exact ⟨Finset.mem_univ _, v, hv, u, Finset.mem_compl.mpr hu, Sym2.eq_swap⟩

lemma feasible_gap {x : Vec n} (hx : IsHeldKarpFeasible x) : x ∈ TSPGap.subtourLP n := by
  refine ⟨hx.2.2.1, fun v => ?_, fun S hs hne => ?_⟩
  · rw [TSPGap.cutSum, cuts_agree]
    exact hx.1 v
  · rw [TSPGap.cutSum, cuts_agree]
    exact hx.2.1 S hs hne

lemma prices_agree (c x : Vec n) : TSPGap.lpCost c x = lpCost c x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Reservations.Near
