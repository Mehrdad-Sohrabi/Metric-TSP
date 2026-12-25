import Reservations.PathAdvanceCrowded

/-!
# Reversing a missed edge at an isolate contact

If a chord from L goes past its ordinary neighbor V along the heavy
path, no other edge can join V to an isolate. The opposite branch
reaches a pole, and from there every isolate, avoiding the two chord
ends. Thus an actual miss at V can be estimated from L as well.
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

namespace Straight
variable (b : q.Straight H T J)
include b

theorem exit_at (hl : L ∈ J ∩ q.ordinary) (edge : (q.indexed H).Adj L P) :
    ∃ A ∈ q.twoTerminals J, A ∈ cluster (q.indexed H) (J.erase L) P := by
  let D := cluster (q.indexed H) (J.erase L) P
  have hp : P ∈ J.erase L :=
    mem_erase.mpr ⟨edge.ne.symm,(mem_usable.mp (q.basis_core b.g.rel.1 b.base edge)).1⟩
  have no (A) (ha : A ∈ D) : A ∉ q.isolates J := by
    have np : P ∉ q.isolates J := fun hi => q.isolate_no_heavy b.g.rel.1 b.base hi edge.symm
    exact propagate_reachable (mem_cluster.mp ha).2 (fun B => B ∉ q.isolates J) np
      (fun _ _ _ eh hi => q.isolate_no_heavy b.g.rel.1 b.base hi eh.1.symm)
  obtain ⟨B,hB⟩ := card_pos.mp ((by decide : 0 < 2).trans_le b.g.many)
  have out : B ∈ J.erase L := mem_erase.mpr ⟨fun h =>
    (mem_sdiff.mp (mem_filter.mp hB).1).2 (h.symm ▸ (mem_inter.mp hl).2),
      (mem_sdiff.mp (mem_filter.mp hB).1).1⟩
  have sub : D ⊂ J.erase L := ⟨fun _ h => (mem_cluster.mp h).1,fun h => no _ (h out) hB⟩
  obtain ⟨A,ha,Y,hy,adj,ny⟩ := cross_of_connected
    ((mem_filter.mp b.g.rel.1).2.core_biconnected.erase L (mem_inter.mp hl).1)
    sub ⟨P,cluster_self _ hp⟩
  have a := (mem_cluster.mp ha).1
  refine ⟨A,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp a).2,?_⟩,no A ha⟩,ha⟩
  intro ord
  have xy : (q.indexed H).Adj A Y :=
    ((b.full (mem_inter.mpr ⟨(mem_erase.mp a).2,ord⟩)).2.2 _ (mem_erase.mp hy).2).mpr
      (mem_usable.mpr ⟨(mem_erase.mp hy).2,adj⟩)
  have step : (remaining (q.indexed H) (J.erase L)).Adj A Y := ⟨xy,a,hy⟩
  exact ny (mem_cluster.mpr ⟨hy,(mem_cluster.mp ha).2.trans step.reachable⟩)

theorem toward_isolate_vacant (hl : L ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary)
    (edge : (q.indexed H).Adj L V) (xi : X ∈ q.isolates J) (vx : X ∈ q.neighbors V) :
    q.Vacant H J L V := by
  intro Z hz ne inside
  obtain ⟨P,split,step⟩ := b.other hl edge
  have vz := (mem_cluster.mp inside).2
  have nz : Z ∉ q.isolates J := by
    have nv : V ∉ q.isolates J := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hv).2
    exact propagate_reachable vz (fun A => A ∉ q.isolates J) nv
      (fun _ _ _ eh hi => q.isolate_no_heavy b.g.rel.1 b.base hi eh.1.symm)
  have notLink : Z ∉ usable R.graph J L := by
    rw [split.full,mem_insert,mem_singleton]
    exact not_or.mpr ⟨ne,fun e => split.separated (e ▸ vz)⟩
  have sep := chord_separates (mem_filter.mp b.g.rel.1).2 split.inside split.full
    (mem_erase.mp (mem_cluster.mp inside).1).2 (q.neighbors_mem hz).2 notLink
  let A := cluster (q.indexed H) (J.erase L) P
  have avoids (Y) (hy : Y ∈ A) : Y ≠ Z :=
    fun eq => split.separated (vz.trans (eq ▸ (mem_cluster.mp hy).2.symm))
  have sub : A ⊆ (J.erase L).erase Z :=
    fun Y hy => mem_erase.mpr ⟨avoids Y hy,(mem_cluster.mp hy).1⟩
  obtain ⟨B,hb,hB⟩ := b.exit_at hl step
  have route := (cluster_connected (q.indexed H) split.right.1 P
    (cluster_self _ split.right.1) B hB).mono ((remaining_le b.le A).trans (remaining_mono _ sub))
  have xb := b.g.isolate_path (mem_inter.mp hl).2 nz hb (avoids _ hB).symm xi
  have xj := mem_sdiff.mp (mem_filter.mp xi).1
  have link : (remaining R.graph ((J.erase L).erase Z)).Adj V X :=
    ⟨(q.neighbors_mem vx).2,mem_erase.mpr ⟨ne.symm,split.flip.right.1⟩,mem_erase.mpr
      ⟨fun eq => nz (eq ▸ xi),mem_erase.mpr ⟨fun eq => xj.2 (eq.symm ▸ (mem_inter.mp hl).2),xj.1⟩⟩⟩
  exact sep (link.reachable.trans (xb.trans route.symm))

end Straight

theorem AssignedMiss.reverse (a : q.AssignedMiss H T J e V L) (hl : L ∈ q.ordinary) :
    q.ArrowMiss H T J e L V := by
  have h := a.toArrowMiss
  have reg := mem_inter.mpr ⟨(mem_usable.mp h.usable_link).1,hl⟩
  obtain ⟨X,hx,hvx⟩ := a.stake_chord
  exact ⟨h.b,reg,h.edge,h.labelEq.trans Sym2.eq_swap,
    h.b.toward_isolate_vacant reg h.owner h.adj.symm (mem_filter.mp hx).1 hvx⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.AssignedMiss.reverse
