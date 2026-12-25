import Reservations.PathNextSecondLeaf

/-!
# §6.7. No non-tree chord enters a flagged owner's heavy branch
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace TwoLeaves
variable (g : q.TwoLeaves H T J)
include g

theorem not_tried (hu : U ∈ J ∩ q.ordinary) (ht : q.valence H U < q.valence T U) :
    q.linksAt H U ⊆ H \ q.trialEdges T J := by
  rw [g.cover,← (g.flagged hu ht).1]
  exact subset_biUnion_of_mem (q.flags H T) (mem_inter.mp hu).1

theorem clear (hu : U ∈ J ∩ q.ordinary) (ht : q.valence H U < q.valence T U)
    (ha : (q.indexed H).Adj U X) : q.Vacant T J U X := by
  intro V hv hne hm
  have hv' := mem_erase.mpr ⟨hne,(mem_cluster.mp hm).1⟩
  obtain ⟨Y,hy,hyx,r⟩ := neighbor_of_reachable (q.indexed T) (J.erase U) hv'
    (mem_cluster.mp hm).2.symm
  have hyu := (mem_erase.mp (mem_erase.mp hy).2).1
  have hyJ := (mem_erase.mp (mem_erase.mp hy).2).2
  obtain ⟨i,j,rfl,rfl,e⟩ := ha.symm
  have he := (edgeGraph_adj.mp e).1
  have hx := (q.block_mem.mp (g.tree.sub (g.keep he))).2.1
  have hx' := (mem_inter.mp hu).1
  have h₁ : s(i,j) ∈ q.linksAt H (q.U j) := mem_filter.mpr ⟨he,by simp⟩
  have no : s(i,j) ∉ q.flags H T (q.U i) := by
    have dis := g.disjoint hx' hx (q.indexed_adj.mpr e).ne.symm
    rw [(g.flagged hu ht).1] at dis
    exact disjoint_left.mp dis h₁
  rcases q.flag_alternative g.rel.1 g.hh.1 g.tree g.keep he no with h|h
  · obtain ⟨Z,a,_⟩ := h.2.has_other (q.indexed_forest g.tree.acyclic) hx'
      (q.indexed_mono g.keep (q.indexed_adj.mpr e))
    have eq := (a.limited Y hyJ hyx).resolve_left hyu
    subst Z
    have bad : ¬ Testable R.graph (q.indexed T) J (q.U i) (q.U j) Y :=
      fun test => (mem_sdiff.mp (g.not_tried hu ht h₁)).2 (mem_filter.mpr
        ⟨g.keep he,_,_,q.options_mem.mpr ⟨hx',h.1,Y,a,test⟩,rfl⟩)
    exact a.exclusion (mem_filter.mp g.rel.1).2
      (q.indexed_le (g.tree.sub.trans (q.block_sub J)))
      (q.block_spanning (mem_filter.mp g.rel.1).1 g.tree) bad
      (mem_erase.mpr ⟨hne,(mem_erase.mp (mem_cluster.mp hm).1).2⟩) (q.neighbors_mem hv).2
      (r.symm.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _))))
  exact hyu (h Y hyJ hyx)

theorem confined (hu : U ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J)
    (ha : (q.indexed T).Adj U W) (hl : Residual.LeafAt (q.indexed T) J W U) :
    q.neighbors U ⊆ insert W (usable R.graph J U) := by
  have hn : ¬ (q.indexed H).Adj U W := fun h => q.isolate_no_heavy g.rel.1 g.hh.1 hw h.symm
  have ht : q.valence H U < q.valence T U :=
    lt_of_not_ge fun h => hn (contained_at g.keep h ha)
  have he : (J.filter ((q.indexed T).Adj U)) = insert W (usable R.graph J U) := by
    have hW : W ∈ J := (mem_sdiff.mp (mem_filter.mp hw).1).1
    refine Eq.symm (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hW,ha⟩) ?_) ?_)
    · intro V hv
      have h := (mem_usable.mp hv).1
      exact mem_filter.mpr ⟨h,q.indexed_mono g.keep (((g.full hu).2.2 V h).mpr hv)⟩
    rw [← q.neighbor_valence g.tree.sub,(g.flagged hu ht).2,
      card_insert_of_notMem (fun h => hn (((g.full hu).2.2 W hW).mpr h)),(g.full hu).2.1]
  intro V hv
  by_contra no
  have h₀ := mem_inter.mp hu
  have hV := q.witness_neighbors (mem_filter.mp g.rel.1).1 h₀.1 h₀.2 hv
  have hv' := mem_erase.mpr ⟨(q.neighbors_mem hv).2.ne.symm,hV⟩
  have hc := q.block_spanning (mem_filter.mp g.rel.1).1 g.tree
  obtain ⟨X,hx,heX,hr⟩ := neighbor_of_reachable (q.indexed T) J hv' (hc V hV U h₀.1)
  have hX := mem_erase.mp hx
  have hxin : X ∈ insert W (usable R.graph J U) :=
    he ▸ (mem_filter.mpr ⟨hX.2,heX⟩ : X ∈ J.filter ((q.indexed T).Adj U))
  have ne : V ≠ X := fun e => no (e.symm ▸ hxin)
  rcases mem_insert.mp hxin with rfl|h
  · obtain ⟨Y,hy,hyx,_⟩ := neighbor_of_reachable (q.indexed T) (J.erase U)
      (mem_erase.mpr ⟨ne,hv'⟩) hr
    exact (mem_erase.mp (mem_erase.mp hy).2).1
      (hl _ (mem_erase.mp (mem_erase.mp hy).2).2 hyx)
  exact g.clear hu ht (((g.full hu).2.2 _ hX.2).mpr h) V hv ne (mem_cluster.mpr ⟨hv',hr.symm⟩)

end TwoLeaves
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoLeaves.confined
