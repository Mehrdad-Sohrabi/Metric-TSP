import Reservations.PathAdvanceReserve
import Reservations.PathNextPending

/-! # The three incident branches of a pending leaf's owner -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure Route
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W V Y X Z : Piece n}
  {H T : Labels q.final.card}

theorem PendingLeaf.fork (p : q.PendingLeaf H T J U W) (b : q.Straight H T J)
    (ne : V ≠ Y) (hv : q.SecondChord J U W V) (hy : q.SecondChord J U W Y) :
    ∃ X Z, q.Fork T J U W V Y X Z ∧ X ∈ q.ordinary ∧ Z ∈ q.ordinary := by
  have wt := mem_sdiff.mp (mem_filter.mp p.terminal).1
  have sub := q.blocks.sub _ (mem_filter.mp b.g.rel.1).1
  have old : W ∈ q.neighbors U := mem_filter.mpr
    ⟨sub wt.1,q.indexed_le (b.tree.sub.trans (q.block_sub J)) p.attached⟩
  have sep := b.opposite p.ordinary p.terminal old hv.1 hy.1 hv.2.1 hy.2.1 ne
    hv.2.2.1 hy.2.2.1 hv.2.2.2 hy.2.2.2
  obtain ⟨X,hX,hx,rv⟩ := b.side p.ordinary hv.1 hv.2.1
  obtain ⟨Z,hZ,hz,ry⟩ := b.side p.ordinary hy.1 hy.2.1
  have diff := b.different_sides p.terminal sep rv ry
  have hw (D) (hd : D ∈ q.ordinary) : D ≠ W := fun eq => wt.2 (eq ▸ hd)
  refine ⟨X,Z,⟨p.ordinary,wt.1,(mem_inter.mp hv.1).1,(mem_inter.mp hy.1).1,hv.2.1,hy.2.1,
    hw _ (mem_inter.mp hv.1).2,hw _ (mem_inter.mp hy.1).2,q.indexed_mono b.keeps hx,
    q.indexed_mono b.keeps hz,p.attached,diff,hw _ (p.sides X hx),hw _ (p.sides Z hz),?_,
    rv.mono (Residual.remaining_le (q.indexed_mono b.keeps) _),
    ry.mono (Residual.remaining_le (q.indexed_mono b.keeps) _)⟩,p.sides X hx,p.sides Z hz⟩
  have ha := b.full p.ordinary
  have pair : {X,Z} ⊆ usable R.graph J U := insert_subset
    ((ha.2.2 _ hX).mp hx) (singleton_subset_iff.mpr ((ha.2.2 _ hZ).mp hz))
  have eq := eq_of_subset_of_card_le pair (by rw [ha.2.1,card_pair diff])
  have sub' := pair.trans (q.usable_neighbors sub U)
  ext D
  rw [mem_insert,mem_insert,mem_singleton]
  have both : D ∈ usable R.graph J U ↔ D = X ∨ D = Z := by rw [← eq,mem_insert,mem_singleton]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_cases hy : D ∈ usable R.graph J U
    · exact (both.mp hy).elim Or.inl (fun e => Or.inr (Or.inl e))
    exact .inr (.inr (p.only D h hy))
  rcases h with rfl|rfl|rfl
  · exact sub' (mem_insert_self _ _)
  · exact sub' (mem_insert_of_mem (mem_singleton_self _))
  exact old

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PendingLeaf.fork
