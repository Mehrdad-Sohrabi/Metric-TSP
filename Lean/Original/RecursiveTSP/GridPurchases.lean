import RecursiveTSP.GridRegions

/-! Exact decomposition of the Kruskal purchases into actual merges. -/
noncomputable section
namespace RecursiveTSP.Price.Grid
open TSPGap Finset Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {T : Labels n}
variable {d : Grid c x}

instance : Fintype (Region d) := Fintype.ofInjective Region.P Region.P_injective

/-- The strict sublevel rank identity also holds before counting, as
equality of reachability relations. -/
theorem low_reach (hT : IsKruskal (-c) T) (t : ℝ) :
    (edgeGraph (T ∩ low c t)).Reachable = (edgeGraph (low c t)).Reachable := by
  by_cases h : (low c t).Nonempty
  · obtain ⟨a, ha, hmax⟩ := exists_max_image (low c t) c h
    have hl : low c t = levelSet (-c) (-c a) := by
      ext e
      rw [mem_levelSet, Pi.neg_apply, neg_le_neg_iff]
      exact ⟨fun he => ⟨(mem_filter.mp he).1, hmax e he⟩,
        fun he => mem_filter.mpr ⟨he.1, he.2.trans_lt (mem_filter.mp ha).2⟩⟩
    rw [hl]
    exact hT.2 _
  rw [not_nonempty_iff_eq_empty.mp h, inter_empty]

theorem mst_separates (hT : IsKruskal (-c) T) {u v : Fin n} (he : s(u,v) ∈ T)
    {t : ℝ} (ht : t ≤ c s(u,v)) : ¬ (edgeGraph (low c t)).Reachable u v := by
  have hA : (edgeGraph T).Adj u v :=
    edgeGraph_adj.mpr ⟨he, fun h => hT.1.1 _ he (Sym2.mk_isDiag_iff.mpr h)⟩
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
    (isAcyclic_edgeGraph_of_isSpanningTree hT.1) hA
  rw [← low_reach hT t]
  intro h
  refine SimpleGraph.isBridge_iff.mp hb (h.mono ?_)
  intro a b ha
  obtain ⟨ha',hne⟩ := edgeGraph_adj.mp ha
  obtain ⟨h1,h2⟩ := mem_inter.mp ha'
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  exact ⟨edgeGraph_adj.mpr ⟨h1,hne⟩,fun h' => (not_lt.mpr ht) (h' ▸ (mem_filter.mp h2).2)⟩

namespace Region
variable (R : Region d)

def buys (T : Labels n) : Labels n :=
  (T.filter (fun e => 0 < c e ∧ d.index e = R.level)) ∩ insideEdges R.P

theorem mem_buys {e : Sym2 (Fin n)} : e ∈ R.buys T ↔
    (e ∈ T ∧ 0 < c e ∧ d.index e = R.level) ∧ e ∈ insideEdges R.P := by
  simp only [buys, mem_filter, mem_inter]

theorem level_active (hT : IsKruskal (-c) T) : R.level ∈ d.layers T := by
  by_contra h
  have hz : (T.filter (fun e => 0 < c e)).filter (fun e => d.index e = R.level) = ∅ :=
    eq_empty_of_forall_notMem (fun e he =>
      h (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩))
  rw [d.purchases hT] at hz
  have heq : T ∩ d.F (R.level+1) = T ∩ d.F R.level :=
    Subset.antisymm (sdiff_eq_empty_iff_subset.mp hz)
      (inter_subset_inter_left (d.F_mono (by omega)))
  have hr : (edgeGraph (d.F (R.level+1))).Reachable = (edgeGraph (d.F R.level)).Reachable := by
    unfold F at heq ⊢
    rw [← low_reach hT (d.s (R.level+1)), ← low_reach hT (d.s R.level), heq]
  obtain ⟨U,hu,hs⟩ := R.strict
  obtain ⟨v,hv⟩ := hu.nonempty
  apply hs.2
  intro w hw
  exact hu.absorb hv (hr ▸ R.upper.reach (hs.1 hv) hw)

theorem buys_disjoint {R S : Region d} (hne : R ≠ S) (T : Labels n) :
    Disjoint (R.buys T) (S.buys T) := by
  refine disjoint_left.mpr (fun e hr hs => ?_)
  obtain ⟨⟨_,_,her⟩,hr'⟩ := R.mem_buys.mp hr
  obtain ⟨⟨_,_,hes⟩,hs'⟩ := S.mem_buys.mp hs
  obtain ⟨v,hv⟩ := exists_mem_sym2 e
  exact disjoint_left.mp (Region.disjoint (her.symm.trans hes) hne)
    ((mem_insideEdges.mp hr').2 v hv) ((mem_insideEdges.mp hs').2 v hv)

theorem bought {e : Sym2 (Fin n)} (hT : IsKruskal (-c) T) (he : e ∈ T) (hpos : 0 < c e) :
    ∃ R : Region d, e ∈ R.buys T := by
  induction e using Sym2.ind with
  | _ u v =>
    let i := d.index s(u,v)
    let A := compVerts ((edgeGraph (d.F i)).connectedComponentMk u)
    let P := compVerts ((edgeGraph (d.F (i+1))).connectedComponentMk u)
    have ha : d.Cell i A := ⟨_,rfl⟩
    have hp : d.Cell (i+1) P := ⟨_,rfl⟩
    have hua : u ∈ A := mem_compVerts.mpr rfl
    have hup : u ∈ P := mem_compVerts.mpr rfl
    obtain ⟨hlo,hhi⟩ := d.index_spec _ hpos
    have huv : u ≠ v := fun h => hT.1.1 _ he (Sym2.mk_isDiag_iff.mpr h)
    have hadj : (edgeGraph (d.F (i+1))).Adj u v :=
      edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.1 he,hhi⟩,huv⟩
    have hvp := hp.absorb hup hadj.reachable
    have hs : A ⊂ P := ⟨ha.mono hp (by omega) hua hup,
      fun h => mst_separates hT he hlo (ha.reach hua (h hvp))⟩
    let R : Region d := ⟨i,P,hp,⟨A,ha,hs⟩⟩
    refine ⟨R,R.mem_buys.mpr ⟨⟨he,hpos,rfl⟩,mem_insideEdges.mpr ⟨hT.1.1 _ he,?_⟩⟩⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hup
    · exact hvp

theorem total_cost (hT : IsKruskal (-c) T) (hc : ∀ e, 0 ≤ c e) :
    (∑ R : Region d, ∑ e ∈ R.buys T, c e) = ∑ e ∈ T, c e := by
  have hdisj : (↑(univ : Finset (Region d)) : Set (Region d)).PairwiseDisjoint
      (fun R => R.buys T) := fun _ _ _ _ h => buys_disjoint h T
  rw [← sum_biUnion hdisj]
  apply sum_subset
  · intro e he
    obtain ⟨R, -, h⟩ := mem_biUnion.mp he
    exact (R.mem_buys.mp h).1.1
  · intro e he h
    refine le_antisymm (le_of_not_gt fun h' => h ?_) (hc e)
    obtain ⟨R,hR⟩ := bought (d := d) hT he h'
    exact mem_biUnion.mpr ⟨R, mem_univ _, hR⟩

end Region
end RecursiveTSP.Price.Grid
