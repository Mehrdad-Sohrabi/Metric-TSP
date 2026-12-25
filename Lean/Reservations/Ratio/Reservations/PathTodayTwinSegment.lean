import Reservations.PathTodayTwinBypass

/-!
# §6.7. Last-neighbour segments of the two failed links

Exclude all isolated terminals when selecting the last neighbour.
A terminal path avoiding both deleted vertices ensures that no
intermediate vertex is a terminal. Nor can a second owner be
intermediate, since it has a chord to an isolate.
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


structure TwinSegment (q : Schedule R R.children) (J : Finset (Piece n))
    (U X Z : Piece n) (I : Finset (Piece n)) : Prop where
  inside : I ⊆ J ∩ q.ordinary
  left : U ∉ I
  right : Z ∉ I
  tip : Z ∈ J
  different : U ≠ Z
  apart : Z ∉ q.isolates J
  not_start : Z ≠ X
  supported : Z ∈ q.neighbors U
  hits : q.neighbors U ⊆ insert X (q.isolates J ∪ insert Z I)
  closed : ∀ V ∈ I, q.neighbors V ⊆ insert U (insert Z I)

namespace TwinEnd
variable (a : q.TwinEnd H T J U X)
include a

theorem segment : ∃ Z I, q.TwinSegment J U X Z I := by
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
      ((h.pole_path ho hzw a.pole hzx (mem_sdiff.mpr ⟨hV,hn⟩)
        (mem_erase.mp (mem_cluster.mp hv).1).1).trans (mem_cluster.mp hv).2.symm)
  refine ⟨Z,I,sub,h₁,h₂,hZ,huZ,hzw,hzx,hzn,?_,?_⟩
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

theorem not_inside {K : Finset (Piece n)} (b : q.TwinEnd H T J V Y) (s : q.TwinSegment J V Y Z K) : U ∉ K := by
  intro h
  obtain ⟨W,hw,hwn⟩ := a.chord
  rcases mem_insert.mp (s.closed U h hwn) with rfl|h'
  · exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_inter.mp b.owner).2
  rcases mem_insert.mp h' with rfl|hm
  · exact s.apart hw
  exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_inter.mp (s.inside hm)).2

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.segment
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.not_inside
