/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, RecursiveTSP.RegionRank and GridPurchases,
commit 70eaf8c0, Apache-2.0. Uses this draft's grid and cell definitions.
-/
import Reservations.PairOrder
import Reservations.RegionMap

/-!
# Exact number of purchases at one merger

Kruskal induces a tree on every cell, even when multiple edges have
the same price. Subtracting all lower cell trees from the upper tree
leaves precisely one fewer purchase than the number of children.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x}
  {T : Labels n} {i : ℤ} {A : Piece n}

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
  have hd : (↑R.children : Set (Piece n)).PairwiseDisjoint id :=
    fun _ hu _ hv h => R.children_disjoint hu hv h
  have hd' : (↑R.children : Set (Piece n)).PairwiseDisjoint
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

def purchases (T : Labels n) :=
  (T ∩ d.F (R.level+1) ∩ insideEdges R.P) \
    (T ∩ d.F R.level ∩ insideEdges R.P)

theorem purchases_card (hT : IsKruskal (-c) T) :
    (R.purchases T).card + 1 = R.children.card := by
  unfold purchases
  have hs : T ∩ d.F R.level ∩ insideEdges R.P ⊆ T ∩ d.F (R.level+1) ∩ insideEdges R.P :=
    inter_subset_inter (inter_subset_inter Subset.rfl (d.F_mono (by omega))) Subset.rfl
  rw [card_sdiff_of_subset hs]
  have hl := R.lower_count hT
  have hh := R.upper.tree_card hT
  have hp := card_le_card hs
  omega

theorem mem_buys {e : Label n} : e ∈ R.purchases T ↔
    (e ∈ T ∧ 0 < c e ∧ d.index e = R.level) ∧ e ∈ insideEdges R.P := by
  constructor
  · intro he
    obtain ⟨hu,hn⟩ := mem_sdiff.mp he
    obtain ⟨he,hi⟩ := mem_inter.mp hu
    obtain ⟨ht,hf⟩ := mem_inter.mp he
    obtain ⟨ho,hlt⟩ := mem_filter.mp hf
    have lo : d.s R.level ≤ c e := le_of_not_gt fun lt =>
      hn (mem_inter.mpr ⟨mem_inter.mpr ⟨ht,mem_filter.mpr ⟨ho,lt⟩⟩,hi⟩)
    exact ⟨⟨ht,(d.positive _).trans_le lo,d.index_unique lo hlt⟩,hi⟩
  · rintro ⟨⟨ht,hp,eq⟩,hi⟩
    have h := d.index_spec _ hp
    rw [eq] at h
    have ho : e ∈ edgeFinset n := mem_filter.mpr ⟨mem_univ _,(mem_insideEdges.mp hi).1⟩
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨ht,mem_filter.mpr ⟨ho,h.2⟩⟩,hi⟩,
      fun h' => h.1.not_gt (mem_filter.mp (mem_inter.mp (mem_inter.mp h').1).2).2⟩

theorem buys_disjoint {R S : Region d} (hne : R ≠ S) (T : Labels n) :
    Disjoint (R.purchases T) (S.purchases T) := by
  refine disjoint_left.mpr (fun e hr hs => ?_)
  obtain ⟨⟨_,_,her⟩,hr'⟩ := R.mem_buys.mp hr
  obtain ⟨⟨_,_,hes⟩,hs'⟩ := S.mem_buys.mp hs
  obtain ⟨v,hv⟩ := exists_mem_sym2 e
  exact disjoint_left.mp (Region.disjoint (her.symm.trans hes) hne)
    ((mem_insideEdges.mp hr').2 v hv) ((mem_insideEdges.mp hs').2 v hv)

theorem bought {e : Sym2 (Fin n)} (hT : IsKruskal (-c) T) (he : e ∈ T) (hpos : 0 < c e) :
    ∃ R : Region d, e ∈ R.purchases T := by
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

end Region
end Reservations.Bands

namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Labels n}
set_option maxHeartbeats 1500000

theorem merger_total (d : Bands c x) (hT : IsKruskal (-c) T) (hc : IsMetric c) :
    (∑ R : Region d, ((R.children.card-1 : ℕ):ℝ)*R.price) =
      ∑ e ∈ T, Grid.basePrice d.u (c e) := by
  have hdisj : (↑(univ : Finset (Region d)) : Set (Region d)).PairwiseDisjoint
      (fun R => R.purchases T) := fun _ _ _ _ h => Region.buys_disjoint h T
  calc
    _ = ∑ R : Region d, ∑ e ∈ R.purchases T, Grid.basePrice d.u (c e) := by
      refine sum_congr rfl fun R _ => ?_
      rw [← R.purchases_card hT, Nat.add_sub_cancel,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨⟨_,hp,eq⟩,_⟩ := R.mem_buys.mp he
      obtain ⟨lo,hi⟩ := d.index_spec _ hp
      rw [eq] at lo hi
      exact (Grid.at_price d lo hi).symm
    _ = _ := by
      rw [← sum_biUnion hdisj]
      apply sum_subset
      · intro e he
        obtain ⟨R, -, h⟩ := mem_biUnion.mp he
        exact (R.mem_buys.mp h).1.1
      intro e he h
      have h0 : c e = 0 := le_antisymm (le_of_not_gt fun hp => h (by
        obtain ⟨R,hR⟩ := Region.bought (d := d) hT he hp
        exact mem_biUnion.mpr ⟨R,mem_univ _,hR⟩)) (hc.nonneg e)
      simp [Grid.basePrice,h0]

end Reservations.Bands
