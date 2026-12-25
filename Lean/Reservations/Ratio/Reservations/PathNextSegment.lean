import Reservations.PathNextRoute

/-!
# §6.7. Segments for the selected internal and external misses

Both usable neighbours lie in the heavy path. The terminal route on
the failed side keeps the opposite interval clear of terminals, even
when the first neighbour on the failed side is ordinary.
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

namespace ArrowMiss
variable (a : q.ArrowMiss H T J e U X)
include a

theorem segment : ∃ Z I, q.TwinSegment J U X Z I ∧ X ∉ I := by
  have h := a.b.g
  have hj := h.rel.1
  have hb := (mem_filter.mp hj).1
  have hc := (mem_filter.mp hj).2
  obtain ⟨hu,ho⟩ := mem_inter.mp a.owner
  have hh := a.usable_link
  obtain ⟨Y,hy,ne⟩ : ∃ Y, usable R.graph J U = {X,Y} ∧ X ≠ Y := by
    obtain ⟨V,D,hne,he⟩ := card_eq_two.mp (q.ordinary_degree hb hu ho)
    rw [he,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact ⟨_,he,hne⟩
    exact ⟨_,he.trans (pair_comm _ _),hne.symm⟩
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
  have sub : I ⊆ J ∩ q.ordinary := by
    intro V hv
    have hV := (mem_erase.mp (mem_erase.mp (mem_cluster.mp hv).1).2).2
    refine mem_inter.mpr ⟨hV,?_⟩
    by_contra hn
    have hY : Y ∈ K := cluster_start hv
    have hnd : Z ∉ usable R.graph J U := by
      rw [hy,mem_insert,mem_singleton]
      exact not_or.mpr ⟨hzx,(mem_erase.mp hY).1.symm⟩
    exact chord_separates hc hu hy hZ (q.neighbors_mem hzn).2 hnd
      ((a.to_terminal hzn hzx hzw (mem_sdiff.mpr ⟨hV,hn⟩)
        (mem_erase.mp (mem_cluster.mp hv).1).1).trans (mem_cluster.mp hv).2.symm)
  have miss : X ∉ I := by
    intro hv
    have hY : Y ∈ K := cluster_start hv
    have hnd : Z ∉ usable R.graph J U := by
      rw [hy,mem_insert,mem_singleton]
      exact not_or.mpr ⟨hzx,(mem_erase.mp hY).1.symm⟩
    exact chord_separates hc hu hy hZ (q.neighbors_mem hzn).2 hnd (mem_cluster.mp hv).2.symm
  refine ⟨Z,I,⟨sub,h₁,h₂,hZ,huZ,hzw,hzx,hzn,?_,?_⟩,miss⟩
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

theorem not_inside {f : Label q.final.card} {K : Finset (Piece n)} (b : q.ArrowMiss H T J f V Y) (s : q.TwinSegment J V Y Z K) : U ∉ K := by
  intro h
  obtain ⟨W,hw,hwn⟩ := a.chord
  rcases mem_insert.mp (s.closed U h hwn) with rfl|h'
  · exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_inter.mp b.owner).2
  rcases mem_insert.mp h' with rfl|hm
  · exact s.apart hw
  exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_inter.mp (s.inside hm)).2

theorem tip_hit (s : q.TwinSegment J U X Z I) :
    ∃ W ∈ insert U I, (core R.graph J).Adj W Z := by
  obtain ⟨Y,j,adj⟩ := a.b.other a.owner a.adj
  have hu := mem_inter.mp a.owner
  have hj := a.b.g.rel.1
  have hy := q.basis_core hj a.b.base adj
  have hn := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp hj).1) _ hy
  have hz : Y ∈ insert Z I :=
    (mem_union.mp ((mem_insert.mp (s.hits hn)).resolve_left j.different.symm)).resolve_left
      (fun hi => disjoint_left.mp (mem_filter.mp hi).2 (usable_symm hu.1 hy) hu.2)
  rcases mem_insert.mp hz with eq|hm
  · exact ⟨U,mem_insert_self _ _,eq ▸ (mem_usable.mp hy).2⟩
  have sub : I ⊂ J.erase U := by
    refine ⟨fun V hv => mem_erase.mpr ⟨fun h => s.left (h ▸ hv),(mem_inter.mp (s.inside hv)).1⟩,
      fun h => s.right (h (mem_erase.mpr ⟨s.different.symm,s.tip⟩))⟩
  obtain ⟨W,hw,V,hv,edge,hno⟩ := cross_of_connected
    ((mem_filter.mp hj).2.core_biconnected.erase U hu.1) sub ⟨Y,hm⟩
  have hin : V ∈ q.neighbors W :=
    mem_filter.mpr ⟨q.blocks.sub _ (mem_filter.mp hj).1 (mem_erase.mp hv).2,edge.1⟩
  have eq := (mem_insert.mp ((mem_insert.mp (s.closed W hw hin)).resolve_left
    (mem_erase.mp hv).1)).resolve_right hno
  exact ⟨W,mem_insert_of_mem hw,eq ▸ edge⟩

end ArrowMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.ArrowMiss.segment
#print axioms Reservations.Bands.Region.Schedule.ArrowMiss.not_inside
