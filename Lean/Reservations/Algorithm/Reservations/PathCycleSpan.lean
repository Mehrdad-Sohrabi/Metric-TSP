import Reservations.PathCycleCapture

/-! # Rank of the union of the retained cycles -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

open Paths.Search

def basisLinks := q.cyclic.biUnion (fun J => (q.circuit J).tree)

theorem basisLinks_sub : q.basisLinks ⊆ q.cycleLinks := by
  intro e he
  obtain ⟨J,hj,he⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨_,hj,(q.circuit J).basis.sub he⟩

theorem span_size : q.basisLinks.card ≤ q.basisSizes := card_biUnion_le

theorem span_eq : numComp q.liftLinks = numComp q.basisLinks := by
  rw [liftLinks,rank_induced q.F_sub q.cycleLinks_sub]
  apply numComp_eq_of_reachable_eq
  funext i j
  apply propext
  refine ⟨fun h => ?_,fun h => h.mono (edgeGraph_mono q.basisLinks_sub)⟩
  refine propagate_reachable h ((edgeGraph q.basisLinks).Reachable i) (.refl _) ?_
  intro u v hu he
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp (edgeGraph_adj.mp he).1
  have hs : (q.circuit J).tree ⊆ q.basisLinks :=
    fun _ ht => mem_biUnion.mpr ⟨J,hj,ht⟩
  apply hu.trans
  refine Reachable.mono (edgeGraph_mono hs) ?_
  rw [(q.circuit J).basis.reach]
  exact (edgeGraph_adj.mpr ⟨h,he.ne⟩).reachable

theorem span_rank :
    (q.final.card : ℝ) - numComp q.liftLinks ≤ q.basisSizes := by
  have hf := q.basisLinks_sub.trans (q.cycleLinks_sub.trans q.F_sub)
  obtain ⟨E,h,_⟩ := extend hf (empty_subset _) (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  have hc := card_add_numComp_of_isAcyclic (h.sub.trans hf) h.acyclic
  rw [numComp_eq_of_reachable_eq h.reach,← q.span_eq] at hc
  have he := (card_le_card h.sub).trans q.span_size
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : q.final.card ≤ q.basisSizes + numComp q.liftLinks)

end Reservations.Bands.Region.Schedule
