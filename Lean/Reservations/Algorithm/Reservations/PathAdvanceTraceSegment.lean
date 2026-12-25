import Reservations.PathAdvanceTraceDirection

/-!
# The one-assignment trace on an arbitrary heavy forest

Following the opposite direction either produces a closed ordinary
segment or encounters a nonordinary vertex or main contact inside
the actual tree path. This argument does not use a straight string
or a bound on the number of heavy components.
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

def traceObstruction (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (U X : Piece n) : Prop :=
  ∃ Z ∈ q.neighbors U, Z ≠ X ∧ Z ∉ q.isolates J ∧
    ∃ V, StrictlyBetween (q.indexed T) J U Z V ∧ (V ∉ q.ordinary ∨ q.MainContact H T J V)

namespace TraceDirection
variable (a : q.TraceDirection H T J U X)
include a

theorem segment (free : ¬q.traceObstruction H T J U X) :
    ∃ Z I, q.TwinSegment J U X Z I ∧ X ∉ I ∧
      ∀ V ∈ I, StrictlyBetween (q.indexed T) J U Z V ∧ ¬q.MainContact H T J V := by
  have hj := a.b.rel.1
  have hb := (mem_filter.mp hj).1
  have hc := (mem_filter.mp hj).2
  obtain ⟨hu,ho⟩ := mem_inter.mp a.owner
  obtain ⟨Y,v,uy⟩ := a.b.other a.full a.adj
  have hy := v.full
  have ne := v.different
  have hy' : Y ∈ usable R.graph J U := by rw [hy];simp
  have hyJ := mem_erase.mpr ⟨(mem_usable.mp hy').2.1.ne.symm,(mem_usable.mp hy').1⟩
  have hyW : Y ∉ q.isolates J := fun hi =>
    disjoint_left.mp (mem_filter.mp hi).2 (usable_symm hu hy') ho
  let N := ((q.neighbors U).erase X) \ q.isolates J
  have hyN : Y ∈ N := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
    q.usable_neighbors (q.blocks.sub _ hb) _ hy'⟩,hyW⟩
  obtain ⟨Z,hz,hm⟩ := exists_max_image N
    (fun Z => (cluster R.graph ((J.erase U).erase Z) Y).card) ⟨Y,hyN⟩
  obtain ⟨hz',hzw⟩ := mem_sdiff.mp hz
  obtain ⟨hzx,hzn⟩ := mem_erase.mp hz'
  have hZ := q.witness_neighbors hb hu ho hzn
  have huZ := (q.neighbors_mem hzn).2.ne
  have hzJ := mem_erase.mpr ⟨huZ.symm,hZ⟩
  let K := (J.erase U).erase Z
  let I := cluster R.graph K Y
  have h₁ : U ∉ I := fun h => (mem_erase.mp (mem_erase.mp (mem_cluster.mp h).1).2).1 rfl
  have h₂ : Z ∉ I := fun h => (mem_erase.mp (mem_cluster.mp h).1).1 rfl
  have adj (V) (hv : V ∈ I) (A) (ha : A ∈ K) (hadj : R.graph.Adj V A) : A ∈ I :=
    mem_cluster.mpr ⟨ha,(mem_cluster.mp hv).2.trans (Adj.reachable
      (show (remaining R.graph K).Adj V A from ⟨hadj,(mem_cluster.mp hv).1,ha⟩))⟩
  have clean {A} (ha : StrictlyBetween (q.indexed T) J U Z A) :
      A ∈ q.ordinary ∧ ¬ q.MainContact H T J A := by
    constructor
    · by_contra h
      exact free ⟨Z,hzn,hzx,hzw,A,ha,.inl h⟩
    exact fun h => free ⟨Z,hzn,hzx,hzw,A,ha,.inr h⟩
  have interior (V) (hv : V ∈ I) : StrictlyBetween (q.indexed T) J U Z V := by
    have yk : Y ∈ K := cluster_start hv
    have init := StrictlyBetween.first (q.indexed_forest a.b.tree.acyclic)
      (q.indexed_mono a.b.keeps uy) (mem_erase.mp hyJ).2
      (mem_erase.mpr ⟨(mem_erase.mp yk).1.symm,hZ⟩) (a.opposite v hzn hzx hzw)
    refine propagate_reachable (mem_cluster.mp hv).2
      (fun W => StrictlyBetween (q.indexed T) J U Z W) init ?_
    intro A B ha edge
    obtain ⟨bz,b⟩ := mem_erase.mp edge.2.2
    exact a.b.inside_closed ha (clean ha).2 (clean ha).1
      (mem_sdiff.mpr ⟨hu,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 ho⟩)
      (mem_sdiff.mpr ⟨hZ,hzw⟩) (q.neighbors_mem hzn).2
      (mem_erase.mp b).2 (mem_erase.mp b).1 bz edge.1
  have sub : I ⊆ J ∩ q.ordinary := fun V hv =>
    mem_inter.mpr ⟨(interior V hv).1,(clean (interior V hv)).1⟩
  have miss : X ∉ I := by
    intro hv
    have hY : Y ∈ K := cluster_start hv
    have hnd : Z ∉ usable R.graph J U := by
      rw [hy,mem_insert,mem_singleton]
      exact not_or.mpr ⟨hzx,(mem_erase.mp hY).1.symm⟩
    exact chord_separates hc hu hy hZ (q.neighbors_mem hzn).2 hnd (mem_cluster.mp hv).2.symm
  refine ⟨Z,I,⟨sub,h₁,h₂,hZ,huZ,hzw,hzx,hzn,?_,?_⟩,miss,fun V hv => ⟨interior V hv,(clean (interior V hv)).2⟩⟩
  · intro V hv
    by_contra hn
    simp only [mem_insert,mem_union,not_or] at hn
    have hm' : V ∈ N := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn.1,hv⟩,hn.2.1⟩
    exact (not_lt_of_ge (hm V hm')) (card_lt_card
      (larger_segment (hc.erase U hu) hyJ hzJ hn.2.2.1 hn.2.2.2))
  intro V hv A ha
  obtain ⟨hV,hO⟩ := mem_inter.mp (sub hv)
  by_cases he : A = U
  · exact mem_insert.mpr (.inl he)
  by_cases he' : A = Z
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl he')))
  have hf := q.witness_neighbors hb hV hO ha
  exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
    (adj V hv A (mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hf⟩⟩) (q.neighbors_mem ha).2))))


theorem segment_or_stop :
    (∃ Z I, q.TwinSegment J U X Z I ∧ X ∉ I) ∨ q.traceObstruction H T J U X := by
  by_cases stop : q.traceObstruction H T J U X
  · exact .inr stop
  obtain ⟨Z,I,s,h,_⟩ := a.segment stop
  exact .inl ⟨Z,I,s,h⟩

end TraceDirection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TraceDirection.segment_or_stop
