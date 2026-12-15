import RecursiveTSP.GridTotals

/-!
# Exact number of purchases at one merger

Kruskal induces a tree on every cell, even when multiple edges have
the same price. Subtracting all lower cell trees from the upper tree
leaves precisely one fewer purchase than the number of children.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid
open TSPGap Finset
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}
  {T : Labels n} {i : ℤ} {A : Shore n}

theorem Cell.tree_card (ha : d.Cell i A) (hT : IsKruskal (-c) T) :
    ((T ∩ d.F i) ∩ insideEdges A).card + 1 = A.card := by
  obtain ⟨u,hu⟩ := ha.nonempty
  let C := (edgeGraph (T ∩ d.F i)).connectedComponentMk u
  have he : A = compVerts C := by
    ext v
    rw [mem_compVerts,SimpleGraph.ConnectedComponent.eq]
    change _ ↔ (edgeGraph (T ∩ low c (d.s i))).Reachable v u
    rw [low_reach hT]
    exact ⟨fun hv => ha.reach hv hu, fun h => ha.absorb hu h.symm⟩
  rw [he]
  exact card_inter_insideEdges_compVerts
    (inter_subset_left.trans (subset_edgeFinset_of_isSpanningTree hT.1))
    (isAcyclic_of_subset inter_subset_left (isAcyclic_edgeGraph_of_isSpanningTree hT.1)) C

namespace Region
variable (R : Region d)

theorem child_vertices : R.children.biUnion id = R.P := by
  ext u
  rw [mem_biUnion]
  exact ⟨fun ⟨_,h,h'⟩ => (R.mem_children.mp h).2 h',R.children_cover⟩

theorem child_edges (T : Labels n) :
    R.children.biUnion (fun U => T ∩ d.F R.level ∩ insideEdges U) =
      T ∩ d.F R.level ∩ insideEdges R.P := by
  ext e
  constructor
  · intro he
    obtain ⟨U,hu,hf⟩ := mem_biUnion.mp he
    obtain ⟨ht,hi⟩ := mem_inter.mp hf
    exact mem_inter.mpr ⟨ht,mem_insideEdges.mpr ⟨(mem_insideEdges.mp hi).1,
      fun v hv => (R.mem_children.mp hu).2 ((mem_insideEdges.mp hi).2 _ hv)⟩⟩
  · induction e using Sym2.ind with
    | _ u v =>
      intro he
      obtain ⟨ht,hi⟩ := mem_inter.mp he
      obtain ⟨U,hu,hU⟩ := R.children_cover ((mem_insideEdges.mp hi).2 u (Sym2.mem_mk_left u v))
      have hadj : (edgeGraph (d.F R.level)).Adj u v := edgeGraph_adj.mpr
        ⟨(mem_inter.mp ht).2, mt Sym2.mk_isDiag_iff.mpr (mem_insideEdges.mp hi).1⟩
      have hV := (R.mem_children.mp hu).1.absorb hU hadj.reachable
      refine mem_biUnion.mpr ⟨U,hu,mem_inter.mpr ⟨ht,mem_insideEdges.mpr
        ⟨(mem_insideEdges.mp hi).1,?_⟩⟩⟩
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hU
      · exact hV

theorem lower_count (hT : IsKruskal (-c) T) :
    (T ∩ d.F R.level ∩ insideEdges R.P).card + R.children.card = R.P.card := by
  have hd : (↑R.children : Set (Shore n)).PairwiseDisjoint id :=
    fun _ hu _ hv h => R.children_disjoint hu hv h
  have hd' : (↑R.children : Set (Shore n)).PairwiseDisjoint
      (fun U => T ∩ d.F R.level ∩ insideEdges U) := by
    intro U hu V hv h
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨v,hv'⟩ := exists_mem_sym2 e
    exact disjoint_left.mp (R.children_disjoint hu hv h)
      ((mem_insideEdges.mp (mem_inter.mp he).2).2 v hv')
      ((mem_insideEdges.mp (mem_inter.mp he').2).2 v hv')
  have h := sum_congr (s₁ := R.children) rfl
    (fun U hu => (R.mem_children.mp hu).1.tree_card hT)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
  rw [← R.child_edges,card_biUnion hd',h]
  exact (card_biUnion hd).symm.trans (congrArg card R.child_vertices)

theorem buys_card (hT : IsKruskal (-c) T) :
    (R.buys T).card + 1 = R.children.card := by
  have he : R.buys T = (T ∩ d.F (R.level+1) ∩ insideEdges R.P) \
      (T ∩ d.F R.level ∩ insideEdges R.P) := by
    rw [buys,← filter_filter, d.purchases hT]
    ext e
    simp only [mem_inter,mem_sdiff]
    tauto
  have hs : T ∩ d.F R.level ∩ insideEdges R.P ⊆ T ∩ d.F (R.level+1) ∩ insideEdges R.P :=
    inter_subset_inter (inter_subset_inter Subset.rfl (d.F_mono (by omega))) Subset.rfl
  rw [he,card_sdiff_of_subset hs]
  have hl := R.lower_count hT
  have hh := R.upper.tree_card hT
  have hp := card_le_card hs
  omega

end Region
end RecursiveTSP.Price.Grid
