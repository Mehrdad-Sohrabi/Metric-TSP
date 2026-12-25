import Reservations.PathTwoCapacity

/-!
# Two terminals, finding a skipped end on the opposite side

Deleting one terminal leaves a connected core. All remaining core
edges are heavy since only one terminal is left. This finds an omitted
link on the fundamental cut of each failed test at that terminal.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {H : Labels q.final.card}
  {u v w : Fin q.final.card} {U V Z : Piece n}

theorem two_other (ht : (q.terminals J).card = 2) (hu : U ∈ q.terminals J)
    (hv : V ∈ q.terminals J) (hz : Z ∈ q.terminals J) (hv' : V ≠ U) (hz' : Z ≠ U) :
    V = Z := by
  have h : ((q.terminals J).erase U).card ≤ 1 := by rw [card_erase_of_mem hu,ht]
  exact card_le_one.mp h _ (mem_erase.mpr ⟨hv',hv⟩) _ (mem_erase.mpr ⟨hz',hz⟩)

theorem core_rest (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (hu : q.U u ∈ q.terminals J)
    (hv : q.U v ∈ J.erase (q.U u)) (hw : q.U w ∈ J.erase (q.U u))
    (adj : (core R.graph J).Adj (q.U v) (q.U w)) :
    s(v,w) ∈ q.heavyPool J := by
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  obtain ⟨hw',hw⟩ := mem_erase.mp hw
  by_cases ho : q.U v ∈ q.ordinary
  · exact q.core_pool hj hv hw ho adj
  have ho' : q.U w ∈ q.ordinary := by_contra fun hn => adj.ne
    (q.two_other ht hu (mem_sdiff.mpr ⟨hv,ho⟩) (mem_sdiff.mpr ⟨hw,hn⟩) hv' hw')
  rw [Sym2.eq_swap]
  exact q.core_pool hj hw hv ho' adj.symm

theorem opposite_end (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (h : Forest H (q.heavyPool J)) (hu : q.U u ∈ q.terminals J)
    (he : s(u,v) ∈ H) (hd : 2 ≤ q.valence H (q.U u)) :
    ∃ p ∈ q.heavyPool J \ H, u ∉ p ∧ ¬Paths.Search.joined (H.erase s(u,v)) p := by
  let S := J.erase (q.U u)
  obtain ⟨ne,huJ,hv⟩ := q.pool_ends (h.sub he)
  have hv' : q.U v ∈ S := mem_erase.mpr ⟨fun e => ne (q.U_inj e.symm),hv⟩
  rw [q.neighbor_valence (h.sub.trans inter_subset_right)] at hd
  have hh : ∃ W ∈ J.filter ((q.indexed H).Adj (q.U u)), W ≠ q.U v := by
    by_contra! hn
    have h₁ : (J.filter ((q.indexed H).Adj (q.U u))).card ≤ 1 := card_le_one.mpr
      (fun a ha b hb => (hn a ha).trans (hn b hb).symm)
    omega
  obtain ⟨W,hW,hW'⟩ := hh
  obtain ⟨w,rfl⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp hW).1)
  obtain ⟨hw,adj⟩ := mem_filter.mp hW
  have hw' : q.U w ∈ S := mem_erase.mpr ⟨adj.ne.symm,hw⟩
  have huW := q.indexed_adj.mp adj
  let D := H.erase s(u,v)
  have ha : (edgeGraph D).Adj u w := by
    refine edgeGraph_adj.mpr ⟨mem_erase.mpr ⟨?_,(edgeGraph_adj.mp huW).1⟩,huW.ne⟩
    intro eq
    rcases Sym2.eq_iff.mp eq with e|e
    · exact hW' (congrArg q.U e.2)
    exact huW.ne e.2.symm
  have hr := (mem_filter.mp hj).2.core_biconnected.erase _ huJ _ hw' _ hv'
  by_contra hn
  have hr' : (edgeGraph D).Reachable u v := by
    refine propagate_reachable hr (fun X => ∀ i, q.U i = X → (edgeGraph D).Reachable u i)
      (fun i hi => by rw [q.U_inj hi]; exact ha.reachable) ?_ v rfl
    intro X Y ih step j hY
    obtain ⟨i,hi⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 (mem_erase.mp step.2.1).2)
    subst X Y
    have hp := q.core_rest hj ht hu step.2.1 step.2.2 step.1
    have hnot : u ∉ s(i,j) := by
      intro h'
      rcases Sym2.mem_iff.mp h' with h'|h'
      · exact (mem_erase.mp step.2.1).1 (congrArg q.U h'.symm)
      exact (mem_erase.mp step.2.2).1 (congrArg q.U h'.symm)
    refine (ih i rfl).trans ?_
    by_cases hh : s(i,j) ∈ H
    · exact Adj.reachable (edgeGraph_adj.mpr ⟨mem_erase.mpr ⟨fun eq => hnot
        (eq.symm ▸ Sym2.mem_iff.mpr (.inl rfl)),hh⟩,(q.pool_ends hp).1⟩)
    exact by_contra fun h' => hn ⟨_,mem_sdiff.mpr ⟨hp,hh⟩,hnot,h'⟩
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.acyclic (edgeGraph_adj.mpr ⟨he,ne⟩))
  refine hr'.mono ?_
  intro i j hij
  obtain ⟨hij,ne⟩ := edgeGraph_adj.mp hij
  obtain ⟨hne,hmem⟩ := mem_erase.mp hij
  exact deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨hmem,ne⟩,hne⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.opposite_end
