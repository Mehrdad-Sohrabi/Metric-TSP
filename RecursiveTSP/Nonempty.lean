import RecursiveTSP.Ratio

/-!
# Nonemptiness of the ratio set

The unit discrete metric realizes ratio one at every size at least three.
Both optimization problems have the same unique objective value n there.
-/
noncomputable section
namespace RecursiveTSP
open Finset TSPGap

theorem one_mem_ratios {n : ℕ} {sizes : Set ℕ} (hn : 3 ≤ n) (hs : n ∈ sizes) :
    (1 : ℝ) ∈ ratios sizes := by
  let c : Sym2 (Fin n) → ℝ := fun e => if e.IsDiag then 0 else 1
  have hc : IsMetric c := by
    constructor
    · intro e
      simp only [c]
      split <;> norm_num
    intro i j k
    simp only [c,Sym2.mk_isDiag_iff]
    split_ifs <;> norm_num
    grind
  obtain ⟨_,x,hx,rfl⟩ := lp_nonempty hn c
  obtain ⟨v,w,hw,_⟩ := finite_bound hn hc hx
  have lp (y) (hy : y ∈ subtourLP n) : lpCost c y = n := by
    rw [lpCost,← sum_edgeFinset_eq hy]
    exact sum_congr rfl fun e he => by simp [c,(mem_filter.mp he).2]
  have tour (i : Fin n) (u : (⊤ : SimpleGraph (Fin n)).Walk i i)
      (hu : u.IsHamiltonianCycle) : tourCost c u = n := by
    have hh : u.edges.map c = u.edges.map (fun _ => (1 : ℝ)) :=
      List.map_congr_left fun e he => ite_eq_right
        ((⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (u.edges_subset_edgeSet he))
    rw [tourCost,hh,List.map_const',List.sum_replicate]
    simp [hu.length_eq]
  have h₁ : lpOpt c = n := by
    have hv : lpValues c = {(n : ℝ)} := by
      ext z
      rw [Set.mem_singleton_iff]
      exact ⟨fun ⟨y,hy,he⟩ => he.symm.trans (lp y hy),fun he => ⟨x,hx,(lp x hx).trans he.symm⟩⟩
    rw [lpOpt,hv,csInf_singleton]
  have h₂ : tourOpt c = n := by
    have hv : tourValues c = {(n : ℝ)} := by
      ext z
      rw [Set.mem_singleton_iff]
      exact ⟨fun ⟨i,u,hu,he⟩ => he.symm.trans (tour i u hu),
        fun he => ⟨v,w,hw,(tour v w hw).trans he.symm⟩⟩
    rw [tourOpt,hv,csInf_singleton]
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨n,hs,hn,c,hc,h₁.symm ▸ hp,by rw [h₁,h₂,div_self hp.ne']⟩

theorem one_mem_all_ratios : (1 : ℝ) ∈ ratios Set.univ :=
  one_mem_ratios (n := 3) le_rfl (Set.mem_univ _)

/-- The ratio set is bounded above even before applying the improved rounding theorem. -/
theorem ratios_bddAbove (sizes : Set ℕ) : BddAbove (ratios sizes) := by
  refine ⟨3 / 2,?_⟩
  rintro _ ⟨n,_,hn,c,hc,hpos,rfl⟩
  exact (div_le_iff₀ hpos).mpr ((size_opt hn hc).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (by positivity)) hpos.le))

/-- The supremum in the main statement is at least one. -/
theorem one_le_integralityRatio : 1 ≤ integralityRatio Set.univ :=
  le_csSup (ratios_bddAbove _) one_mem_all_ratios

end RecursiveTSP
