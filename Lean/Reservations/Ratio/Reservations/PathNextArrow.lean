import Reservations.PathNextVacant

/-!
# §6.7. An owner with an isolate chord for each failed prescription

The ownership rule still works at an interior failure with attachments
on both sides. The construction keeps the original path tree.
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

structure ArrowMiss (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (e : Label q.final.card) (U X : Piece n) : Prop where
  b : q.Straight H T J
  owner : U ∈ J ∩ q.ordinary
  edge : e ∈ H \ q.trialEdges T J
  labelEq : Sym2.map q.U e = s(U,X)
  outside : q.Vacant H J U X

theorem Straight.arrow (b : q.Straight H T J) (he : e ∈ H \ q.trialEdges T J) :
    ∃ U X, q.ArrowMiss H T J e U X := by
  obtain ⟨U,X,hu,_,h,_⟩ := q.good_end b.g.rel.1 (b.base.sub (mem_sdiff.mp he).1) T
  have h₀ : e ∈ q.linksAt H U := mem_filter.mpr ⟨(mem_sdiff.mp he).1,by rw [h];simp⟩
  obtain ⟨Y,_,ha,eq⟩ := q.linksAt_other (b.base.sub.trans inter_subset_right) h₀
  have heq : X = Y := by
    rcases Sym2.eq_iff.mp (h.symm.trans eq) with h|h
    · exact h.2
    exact (ha.ne h.1).elim
  subst Y
  rcases b.either hu ha with hv|⟨hx,hv⟩
  · exact ⟨_,_,b,hu,he,h,hv⟩
  exact ⟨_,_,b,hx,he,h.trans Sym2.eq_swap,hv⟩

namespace ArrowMiss
variable (a : q.ArrowMiss H T J e U X)
include a

theorem adj : (q.indexed H).Adj U X := by
  have h₀ : e ∈ q.linksAt H U := mem_filter.mpr ⟨(mem_sdiff.mp a.edge).1,by rw [a.labelEq];simp⟩
  obtain ⟨Y,_,ha,eq⟩ := q.linksAt_other (a.b.base.sub.trans inter_subset_right) h₀
  rcases Sym2.eq_iff.mp (a.labelEq.symm.trans eq) with h|h
  · exact h.2.symm ▸ ha
  exact (ha.ne h.1).elim

theorem usable_link : X ∈ usable R.graph J U :=
  q.basis_core a.b.g.rel.1 a.b.base a.adj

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
      have hg := q.indexed_le (a.b.tree.sub.trans (q.block_sub J)) he
      exact q.basis_core hj a.b.base (a.b.no_extra a.owner hv (no V hv hg) he)
    intro h
    exact q.indexed_mono a.b.keeps (((a.b.full a.owner).2.2 V hv).mpr h)
  have hx := (mem_usable.mp a.usable_link).1
  obtain ⟨Y,b,_⟩ := full.has_other (q.indexed_forest a.b.tree.acyclic) hx
    (q.indexed_mono a.b.keeps a.adj)
  have ht : Testable R.graph (q.indexed T) J U X Y := by
    intro V hv he hvx
    have hr := a.b.heavy_connected a.owner hv (no V hv he)
    have hv' := mem_erase.mpr ⟨he.ne.symm,hv⟩
    obtain ⟨Z,hz,huz,hzv⟩ := neighbor_of_reachable (q.indexed H) J hv' hr.symm
    rcases b.limited Z (mem_erase.mp hz).2 (q.indexed_mono a.b.keeps huz) with rfl|rfl
    · exact (a.outside V (mem_filter.mpr ⟨q.blocks.sub _ hb hv,he⟩) hvx
        (mem_cluster.mpr ⟨hv',hzv.symm⟩)).elim
    exact hzv.symm.mono (remaining_le (q.indexed_mono a.b.keeps) _)
  exact (mem_sdiff.mp a.edge).2 (mem_filter.mpr ⟨a.b.keeps (mem_sdiff.mp a.edge).1,_,_,
    q.options_mem.mpr ⟨hx,ho,Y,b,ht⟩,a.labelEq⟩)

end ArrowMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.arrow
#print axioms Reservations.Bands.Region.Schedule.ArrowMiss.chord
