import Reservations.PathTodayTwin

/-!
# §6.7. A missed end of a single string has an isolate chord

If all neighbours of its owner are in the same heavy component,
the owner is full. A path to any nonterminal-side neighbour cannot
start through the terminal, which has only one heavy neighbour.
This would give a successful trial in the required direction.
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

namespace TwinEnd
variable (a : q.TwinEnd H T J U X)
include a

theorem leaf (hv : V ∈ J) (he : (q.indexed H).Adj X V) : V = U := by
  have ho := (q.basis_touches a.b.base he).resolve_left (mem_sdiff.mp a.terminal).2
  exact a.b.unique_end (directed_mem.mpr ⟨mem_inter.mpr ⟨hv,ho⟩,a.terminal,
    (mem_usable.mp (q.basis_core a.b.g.rel.1 a.b.base he.symm)).2⟩)
    (directed_mem.mpr ⟨a.owner,a.terminal,(mem_usable.mp a.usable_link).2⟩)

theorem no_extra (hv : V ∈ J) (h : V ∉ q.isolates J) (he : (q.indexed T).Adj U V) :
    (q.indexed H).Adj U V := by
  have hr := a.b.heavy_connected a.owner hv h
  have hJ := q.blocks.sub J (mem_filter.mp a.b.g.rel.1).1
  obtain ⟨i,j,rfl,rfl,ha⟩ := he
  have h₁ : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr (hr.mono (remaining_mono _ hJ))
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp a.b.tree.acyclic ha)
    refine h₁.mono ?_
    intro x y h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono a.b.keeps h,?_⟩
    intro ht'
    exact hn ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp h).1)
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)

theorem chord : ∃ W ∈ q.isolates J, W ∈ q.neighbors U := by
  by_contra! hn
  have hj := a.b.g.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨hu,ho⟩ := mem_inter.mp a.owner
  have no (V) (hv : V ∈ J) (he : R.graph.Adj U V) : V ∉ q.isolates J :=
    fun hi => hn V hi (mem_filter.mpr ⟨q.blocks.sub _ hb hv,he⟩)
  have full : Residual.FullAt R.graph (q.indexed T) J U := by
    refine ⟨hu,q.ordinary_degree hb hu ho,fun V hv => ⟨?_,?_⟩⟩
    · intro he
      have hg := q.indexed_le (a.b.tree.sub.trans (q.block_sub _)) he
      exact q.basis_core hj a.b.base (a.no_extra hv (no V hv hg) he)
    intro h
    apply q.indexed_mono a.b.keeps
    rw [a.b.full_basis]
    exact q.ordinary_link hj hu ho h
  obtain ⟨Y,b,_⟩ := full.has_other (q.indexed_forest a.b.tree.acyclic)
    (mem_sdiff.mp a.terminal).1 (q.indexed_mono a.b.keeps a.adj)
  have ht : Testable R.graph (q.indexed T) J U X Y := by
    intro V hv he hvx
    have hr := a.b.heavy_connected a.owner hv (no V hv he)
    obtain ⟨Z,hz,huz,hzv⟩ := neighbor_of_reachable (q.indexed H) J
      (mem_erase.mpr ⟨he.ne.symm,hv⟩) hr.symm
    rcases b.limited Z (mem_erase.mp hz).2 (q.indexed_mono a.b.keeps huz) with rfl|rfl
    · obtain ⟨W,hw,ha,_⟩ := neighbor_of_reachable (q.indexed H) (J.erase U)
        (mem_erase.mpr ⟨hvx,mem_erase.mpr ⟨he.ne.symm,hv⟩⟩) hzv
      exact ((mem_erase.mp (mem_erase.mp hw).2).1 (a.leaf (mem_erase.mp
        (mem_erase.mp hw).2).2 ha)).elim
    exact hzv.symm.mono (remaining_le (q.indexed_mono a.b.keeps) _)
  have h := a.adj
  obtain ⟨i,j,rfl,rfl,ha⟩ := h
  have he := (edgeGraph_adj.mp ha).1
  exact a.failed he rfl (mem_filter.mpr ⟨a.b.keeps he,_,_,
    q.options_mem.mpr ⟨(mem_sdiff.mp a.terminal).1,ho,Y,b,ht⟩,rfl⟩)

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.chord
