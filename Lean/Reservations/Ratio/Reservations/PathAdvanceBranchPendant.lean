import Reservations.PathAdvanceBranchForest

/-!
# Pendant branches on a heavy forest

Except for main contacts and nonleaf terminals, an owner must have a
neighbor in its own pendant set. Two such assignments force every
neighbor other than the two tips into that set.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def branchEligible (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (U X : Piece n) : Prop :=
  ¬q.MainContact H T J U ∧
    (X ∈ q.ordinary ∨ q.LeafAt H J X U ∧ ¬q.MainContact H T J X)

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem extra_branch (hu : U ∈ J ∩ q.ordinary) (main : ¬q.MainContact H T J U)
    (he : (q.indexed T).Adj U V) (no : ¬(q.indexed H).Adj U V)
    (reach : (remaining (q.indexed T) (J.erase U)).Reachable V W) :
    W ∈ q.pendantSet H T J U := by
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  have eq : q.indexed T = q.indexed (H ∪ (T \ H)) := by rw [union_sdiff_of_subset b.keeps]
  rw [eq] at he
  have hi : U ∉ q.isolates J := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 uo
  have hV : V ∈ q.isolates J ∧ ∃ C, q.AttachedAt H T J C U ∧ V ∈ C := by
    by_contra hn
    exact main ⟨mem_sdiff.mpr ⟨uj,hi⟩,V,(q.indexed_union he).resolve_left no,hn⟩
  obtain ⟨_,C,hc,hv⟩ := hV
  refine mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc.1,uo,U,hc,.inl rfl⟩,?_⟩
  change W ∈ C
  refine propagate_reachable reach (fun D => D ∈ C) hv ?_
  rintro X Y hx ⟨hxy,_,hy⟩
  rw [eq] at hxy
  have hk := (q.indexed_union hxy).resolve_left
    (q.isolate_no_heavy b.rel.1 b.base (component_sub hc.1 hx))
  by_cases yi : Y ∈ q.isolates J
  · exact component_adj hc.1 hx yi hk
  have hm : (X,Y) ∈ q.attachments H T J C := directed_mem.mpr
    ⟨hx,mem_sdiff.mpr ⟨(mem_erase.mp hy).2,yi⟩,hk⟩
  obtain ⟨A,_,ha⟩ := hc.2.2
  obtain ⟨f,hf⟩ := card_eq_one.mp hc.2.1
  rw [hf] at hm ha
  exact ((mem_erase.mp hy).1
    (Prod.mk.inj ((mem_singleton.mp hm).trans (mem_singleton.mp ha).symm)).2).elim

end BranchForest
namespace BranchArrow
variable (a : q.BranchArrow H T J e U X)
include a

theorem in_branch (eligible : q.branchEligible H T J U X) (hw : W ∈ q.neighbors U)
    (hne : W ≠ X) (hr : W ∈ cluster (q.indexed T) (J.erase U) X) :
    W ∈ q.pendantSet H T J U := by
  rcases eligible.2 with ho|⟨leaf,main⟩
  · exact (a.clear ho W hw hne hr).elim
  obtain ⟨C,hc,h⟩ :=
    (q.branch_sub a.b.rel.1 a.b.base a.b.keeps leaf main hr).resolve_left hne
  exact mem_biUnion.mpr ⟨C,mem_filter.mpr
    ⟨hc.1,(mem_inter.mp a.owner).2,X,hc,.inr leaf⟩,h⟩

theorem chord (eligible : q.branchEligible H T J U X) :
    ∃ W ∈ q.pendantSet H T J U, W ∈ q.neighbors U := by
  by_contra! hn
  have hj := a.b.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨hu,ho⟩ := mem_inter.mp a.owner
  have near (V) (hv : V ∈ J) (he : R.graph.Adj U V) : V ∈ q.neighbors U :=
    mem_filter.mpr ⟨q.blocks.sub _ hb hv,he⟩
  have kept := candidate_full hj a.b.base a.b.tree a.b.keeps a.owner a.edge a.labelEq a.adj
    (eligible.2.imp_right And.left)
  have full : Residual.FullAt R.graph (q.indexed T) J U := by
    refine ⟨hu,q.ordinary_degree hb hu ho,fun V hv => ⟨?_,?_⟩⟩
    · intro he
      apply q.basis_core hj a.b.base
      by_contra no
      exact hn _ (a.b.extra_branch a.owner eligible.1 he no (.refl V)) (near V hv (a.b.block_tree he))
    intro h
    exact q.indexed_mono a.b.keeps ((kept.2.2 V hv).mpr h)
  have hx := (mem_usable.mp a.usable_link).1
  obtain ⟨Y,b,_⟩ := full.has_other (q.indexed_forest a.b.tree.acyclic) hx
    (q.indexed_mono a.b.keeps a.adj)
  have ht : Testable R.graph (q.indexed T) J U X Y := by
    intro V hv he hvx
    have hv' := mem_erase.mpr ⟨he.ne.symm,hv⟩
    have hr := q.block_spanning hb a.b.tree V hv U hu
    obtain ⟨Z,hz,huz,hzv⟩ := neighbor_of_reachable (q.indexed T) J hv' hr
    rcases b.limited Z (mem_erase.mp hz).2 huz with rfl|rfl
    · exact (hn V (a.in_branch eligible (near V hv he) hvx
        (mem_cluster.mpr ⟨hv',hzv.symm⟩)) (near V hv he)).elim
    exact hzv.symm
  exact (mem_sdiff.mp a.edge).2 (mem_filter.mpr ⟨a.b.keeps (mem_sdiff.mp a.edge).1,_,_,
    q.options_mem.mpr ⟨hx,ho,Y,b,ht⟩,a.labelEq⟩)

end BranchArrow
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchArrow.chord
