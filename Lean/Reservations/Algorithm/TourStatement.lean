import Deterministic.Costs
import TSPGap.Basic

/-!
# The common LP and tour statements

The two upstream libraries make different choices for cost-free loop
coordinates. Every cut and the objective are unchanged when those coordinates
are erased. The output permutation is recovered from the actual list of cities.
-/

namespace Reservations.Poly
open MetricTSP

variable {n : ℕ} {d : Prices n} {t : List ℕ} {x : Sym2 (Fin n) → ℝ}

/-- The compact LP solver fixes the loop coordinates to zero. -/
def offDiagonal (x : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  if e.IsDiag then 0 else x e

private theorem cuts (S : Finset (Fin n)) :
    TSPGap.cutEdges S = cut (completeEdges (Fin n)) S := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    rw [mem_cut, mem_completeEdges_mk, TSPGap.cutEdges, Finset.mem_filter]
    constructor
    · rintro ⟨_, u, hu, v, hv, he⟩
      have hv' := Finset.mem_compl.mp hv
      have hne : u ≠ v := fun h => hv' (h ▸ hu)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hne, Or.inl ⟨hu, hv'⟩⟩
      · exact ⟨hne.symm, Or.inr ⟨hu, hv'⟩⟩
    · rintro ⟨_, ⟨hi,hj⟩ | ⟨hj,hi⟩⟩
      · exact ⟨Finset.mem_univ _, i, hi, j, Finset.mem_compl.mpr hj, rfl⟩
      · exact ⟨Finset.mem_univ _, j, hj, i, Finset.mem_compl.mpr hi, Sym2.eq_swap⟩

theorem cut_offDiagonal (S : Finset (Fin n)) :
    ∑ e ∈ cut (completeEdges (Fin n)) S, offDiagonal x e = TSPGap.cutSum x S := by
  rw [TSPGap.cutSum, cuts]
  refine Finset.sum_congr rfl fun e he => ?_
  exact ite_eq_right (mem_completeEdges.mp (Finset.mem_filter.mp he).1)

theorem feasible (hx : x ∈ TSPGap.subtourLP n) : IsHeldKarpFeasible (offDiagonal x) := by
  refine ⟨fun v => (cut_offDiagonal _).trans (hx.2.1 v), ?_, ?_, ?_⟩
  · intro S hS hne
    rw [cut_offDiagonal]; exact hx.2.2 S hS hne
  · intro e
    unfold offDiagonal
    split
    · exact le_rfl
    · exact hx.1 e
  · intro e he
    exact ite_eq_left he

theorem objective (c x : Sym2 (Fin n) → ℝ) :
    lpCost c (offDiagonal x) = TSPGap.lpCost c x := by
  refine Finset.sum_congr rfl fun e he => ?_
  rw [offDiagonal, ite_eq_right (mem_completeEdges.mp he), mul_comm]

theorem cost_sum (hn : 3 ≤ n) (d : Prices n) (ht : IsTour n t) :
    cycleCost d ht = ∑ i : Fin n, (d s(tourEquiv ht i, tourEquiv ht (finRotate n i)) : ℝ) := by
  rw [cycleCost, cycleEdges, Finset.sum_image
    (fun i _ j _ h => cycleEdge_injective hn (tourEquiv ht) h)]
  rfl

/-- Bound for the actual list of cities. The same order works against every
real feasible point, with its own benchmark and strictness test. -/
def Achieves (d : Prices n) (t : List ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), t = List.ofFn (fun i => (σ i).val) ∧
    ∀ x ∈ TSPGap.subtourLP n,
      let C := ∑ i : Fin n, (d s(σ i, σ (finRotate n i)) : ℝ)
      let L := TSPGap.lpCost (fun e => (d e : ℝ)) x
      C ≤ (1499899562692 / 1000000000000 : ℝ) * L ∧
      (0 < L → C < (1499899562692 / 1000000000000 : ℝ) * L)

theorem achieves (hn : 3 ≤ n) (ht : IsTour n t)
    (h : ∀ x, IsHeldKarpFeasible x → Bound (cycleCost d ht) (lpCost (realCost d) x)) :
    Achieves d t := by
  refine ⟨tourEquiv ht, (equivToTour_tourEquiv ht).symm, ?_⟩
  intro x hx
  have hb := h _ (feasible hx)
  rw [cost_sum hn, objective] at hb
  exact hb

/-- An estimate at one optimum extends to all LP points. No positivity
assumption on the optimum is needed. -/
theorem achieves_of_optimum (hn : 3 ≤ n) (ht : IsTour n t)
    (ho : IsHeldKarpOptimal (realCost d) x)
    (hb : Bound (cycleCost d ht) (lpCost (realCost d) x)) : Achieves d t := by
  refine achieves hn ht (fun y hy => ?_)
  rcases (ho.2 y hy).eq_or_lt with he|hlt
  · rw [← he]; exact hb
  · have hs := hb.1.trans_lt (mul_lt_mul_of_pos_left hlt (by norm_num [target] : 0 < target))
    exact ⟨hs.le,fun _ => hs⟩

end Reservations.Poly
