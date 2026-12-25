import Reservations.PathAdvanceTraceSides

/-!
# A tight pendant consists of the single moved leaf

An attached leaf terminal would be a nonordinary retained side,
which the two senders exclude. The unique attachment therefore joins
the ordinary host directly to the isolate.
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

namespace BranchBatch.Pressed
variable {M : q.BranchBatch H T J} (h : M.Pressed U W)
include h

theorem singleton_attachment : q.AttachedAt H T J {W} U := by
  obtain ⟨C,hc,hw⟩ := mem_biUnion.mp h.owns
  have all : C ⊆ q.pendantSet H T J U := fun _ hy => mem_biUnion.mpr ⟨C,hc,hy⟩
  rw [h.sole] at all
  have eq := Subset.antisymm all (singleton_subset_iff.mpr (show W ∈ C from hw))
  subst C
  obtain ⟨_,_,V,hv,near⟩ := mem_filter.mp hc
  rcases near with e | leaf
  · exact e ▸ hv
  have mem : U ∈ J.filter ((q.indexed H).Adj V) := by rw [leaf.2]; simp
  exact ((mem_sdiff.mp leaf.1).2 (h.ordinary_sides (mem_filter.mp mem).2.symm)).elim

theorem unique_link : q.attachments H T J {W} = {(W,U)} := by
  obtain ⟨_,one,X,hx,link⟩ := h.singleton_attachment
  have eq := mem_singleton.mp hx
  subst X
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr link) (by rw [one,card_singleton])).symm

theorem attached : (q.indexed T).Adj U W := by
  have link : (W,U) ∈ q.attachments H T J {W} := by rw [h.unique_link]; simp
  exact q.indexed_mono sdiff_subset (directed_mem.mp link).2.2.symm

theorem leaf : Residual.LeafAt (q.indexed T) J W U := by
  intro V hv wv
  have eq : q.indexed T = q.indexed (H ∪ (T \ H)) := by rw [union_sdiff_of_subset M.path.keeps]
  rw [eq] at wv
  have k := (q.indexed_union wv).resolve_left
    (q.isolate_no_heavy M.path.rel.1 M.path.base h.terminal)
  by_cases vi : V ∈ q.isolates J
  · have mem := component_adj h.singleton_attachment.1 (mem_singleton_self W) vi k
    exact (k.ne (mem_singleton.mp mem).symm).elim
  have link : (W,V) ∈ q.attachments H T J {W} := directed_mem.mpr
    ⟨mem_singleton_self _,mem_sdiff.mpr ⟨hv,vi⟩,k⟩
  rw [h.unique_link] at link
  exact (Prod.mk.inj (mem_singleton.mp link)).2

theorem only_chord (hx : x ∈ subtourLP n) (hq : q.Full)
    (hv : V ∈ q.neighbors U) (hn : V ∉ usable R.graph J U) : V = W := by
  obtain ⟨e,f,ne,eq,ok,ok'⟩ := M.trace_pair hx hq h.host
  have a := M.assigned (show e ∈ M.fiber U by rw [eq];simp)
  have b := M.assigned (show f ∈ M.fiber U by rw [eq];simp)
  rw [a.full_pair b ne,mem_insert,mem_singleton,not_or] at hn
  have owned := (mem_insert.mp ((mem_insert.mp (a.only_own b ok ok' ne hv)).resolve_left
    hn.1)).resolve_left hn.2
  rwa [h.sole,mem_singleton] at owned

end BranchBatch.Pressed
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.Pressed.leaf
