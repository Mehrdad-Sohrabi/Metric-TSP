import Reservations.PathNextOpposed

/-!
# §6.7. A disjoint set of pendant terminals for every owner

Keep an isolate at U if it cannot be reached through an ordinary
heavy neighbour in T-U. Orient a missed ordinary link away from the
branch that contains an additional chord. Both conditions use the
chosen search tree with all its attachments in place.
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

def stake (q : Schedule R R.children) (H T : Labels q.final.card) (J : Finset (Piece n))
    (U : Piece n) :=
  (q.isolates J).filter fun W =>
    ∀ V ∈ J ∩ q.ordinary, (q.indexed H).Adj U V →
      ¬ (remaining (q.indexed T) (J.erase U)).Reachable V W

structure AssignedMiss (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (e : Label q.final.card) (U X : Piece n) : Prop
    extends q.ArrowMiss H T J e U X where
  clear : X ∈ q.ordinary → q.Vacant T J U X

namespace Straight
variable (b : q.Straight H T J)
include b

theorem to_heavy (h : q.Vacant T J U X) : q.Vacant H J U X :=
  fun V hv hn hm => h V hv hn (mem_cluster.mpr ⟨(mem_cluster.mp hm).1,
    (mem_cluster.mp hm).2.mono (remaining_le (q.indexed_mono b.keeps) _)⟩)

theorem assign (he : e ∈ H \ q.trialEdges T J) :
    ∃ U X, q.AssignedMiss H T J e U X := by
  obtain ⟨U,X,a⟩ := b.arrow he
  by_cases ho : X ∈ q.ordinary
  · by_cases h : q.Vacant T J U X
    · exact ⟨_,_,a,fun _ => h⟩
    have hh := b.opposed a.owner a.adj h
    exact ⟨X,U,⟨⟨b,mem_inter.mpr ⟨(mem_usable.mp a.usable_link).1,ho⟩,
      he,a.labelEq.trans Sym2.eq_swap,b.to_heavy hh⟩,fun _ => hh⟩⟩
  exact ⟨_,_,a,fun ho' => (ho ho').elim⟩

theorem stake_adj (hw : W ∈ q.isolates J) (ha : (q.indexed T).Adj U W) :
    W ∈ q.stake H T J U := by
  refine mem_filter.mpr ⟨hw,?_⟩
  intro V hv he
  exact forest_split (q.indexed_forest b.tree.acyclic) (q.indexed_mono b.keeps he) ha
    (fun eq => (mem_sdiff.mp (mem_filter.mp hw).1).2 (eq ▸ (mem_inter.mp hv).2))

end Straight

namespace AssignedMiss
variable (a : q.AssignedMiss H T J e U X)
include a

theorem stake_chord : ∃ W ∈ q.stake H T J U, W ∈ q.neighbors U := by
  by_contra! hn
  have hj := a.b.g.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨hu,ho⟩ := mem_inter.mp a.owner
  have near (V) (hv : V ∈ J) (he : R.graph.Adj U V) : V ∈ q.neighbors U :=
    mem_filter.mpr ⟨q.blocks.sub _ hb hv,he⟩
  have full : Residual.FullAt R.graph (q.indexed T) J U := by
    refine ⟨hu,q.ordinary_degree hb hu ho,fun V hv => ⟨?_,?_⟩⟩
    · intro he
      have hi : V ∉ q.isolates J :=
        fun h => hn _ (a.b.stake_adj h he) (near V hv (a.b.block_tree he))
      exact q.basis_core hj a.b.base (a.b.no_extra a.owner hv hi he)
    intro h
    exact q.indexed_mono a.b.keeps (((a.b.full a.owner).2.2 V hv).mpr h)
  have hx := (mem_usable.mp a.toArrowMiss.usable_link).1
  obtain ⟨Y,b,_⟩ := full.has_other (q.indexed_forest a.b.tree.acyclic) hx
    (q.indexed_mono a.b.keeps a.toArrowMiss.adj)
  have ht : Testable R.graph (q.indexed T) J U X Y := by
    intro V hv he hvx
    have hv' := mem_erase.mpr ⟨he.ne.symm,hv⟩
    by_cases hi : V ∈ q.isolates J
    · have bad : V ∉ q.stake H T J U := fun h => hn _ h (near V hv he)
      rw [stake,mem_filter] at bad
      have h := not_and.mp bad hi
      push Not at h
      obtain ⟨Z,hz,huz,hr⟩ := h
      rcases b.limited Z (mem_inter.mp hz).1 (q.indexed_mono a.b.keeps huz) with rfl|rfl
      · exact (a.clear (mem_inter.mp hz).2 V (near V hv he) hvx (mem_cluster.mpr ⟨hv',hr⟩)).elim
      exact hr
    have hr := a.b.heavy_connected a.owner hv hi
    obtain ⟨Z,hz,huz,hzv⟩ := neighbor_of_reachable (q.indexed H) J hv' hr.symm
    rcases b.limited Z (mem_erase.mp hz).2 (q.indexed_mono a.b.keeps huz) with rfl|rfl
    · exact (a.outside V (near V hv he) hvx (mem_cluster.mpr ⟨hv',hzv.symm⟩)).elim
    exact hzv.symm.mono (remaining_le (q.indexed_mono a.b.keeps) _)
  exact (mem_sdiff.mp a.edge).2 (mem_filter.mpr ⟨a.b.keeps (mem_sdiff.mp a.edge).1,_,_,
    q.options_mem.mpr ⟨hx,ho,Y,b,ht⟩,a.labelEq⟩)

end AssignedMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.AssignedMiss.stake_chord
