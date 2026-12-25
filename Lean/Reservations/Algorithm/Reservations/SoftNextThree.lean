import Reservations.SoftNextSides

/-! # Three marks among four terminals also suffice -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {X : Piece n}

theorem full_of_large (hX : X ∈ q.isolates J) (h : 3 ≤ (usable R.graph J X).card)
    (four : (q.terminals J).card = 4) :
    ∀ p ∈ q.terminals J, p ≠ X → p ∈ usable R.graph J X := by
  obtain ⟨xt,xo⟩ := mem_filter.mp hX
  have sub : usable R.graph J X ⊆ (q.terminals J).erase X := by
    intro v hv
    obtain ⟨vj,adj,_⟩ := mem_usable.mp hv
    exact mem_erase.mpr ⟨adj.ne.symm,mem_sdiff.mpr ⟨vj,disjoint_left.mp xo hv⟩⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem xt,four];exact h)
  intro p hp ne
  rw [eq]
  exact mem_erase.mpr ⟨ne,hp⟩

theorem fourth_large (hj : J ∈ q.cyclic) (hX : X ∈ q.terminals J)
    (four : (q.terminals J).card = 4) (many : 3 ≤ (q.marked J).card) :
    3 ≤ (usable R.graph J X).card := by
  by_contra! no
  have nx : X ∉ q.largeEnds J := fun h => no.not_ge (mem_filter.mp h).2
  have dx := largeEnd_degree hj (mem_sdiff.mp hX).1 nx
  have sub : q.marked J ⊆ (q.terminals J).erase X :=
    fun _ h => mem_erase.mpr ⟨fun e => nx (e ▸ q.mark_large J h),q.mark_terminal_base _ h⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hX,four];exact many)
  have hb := (mem_filter.mp hj).1
  have hs : q.allCore J ⊆ q.blockEdges J := filter_subset _ _
  have degree (v) (hv : v ∈ J) :
      q.valence (q.allCore J) v = (usable R.graph J v).card := by
    rw [q.neighbor_valence hs,q.neighbors_allCore hb hv]
  have cnt := q.valence_sum hs
  have ord (v) (hv : v ∈ J ∩ q.ordinary) : q.valence (q.allCore J) v = 2 := by
    obtain ⟨vj,vo⟩ := mem_inter.mp hv
    rw [degree v vj,q.ordinary_degree hb vj vo]
  have other (v) (hv : v ∈ (q.terminals J).erase X) : q.valence (q.allCore J) v = 3 := by
    rw [← eq] at hv
    rw [degree v (mem_filter.mp hv).1,(mem_filter.mp hv).2.2.2.1]
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals,← add_sum_erase _ _ hX,
    degree _ (mem_sdiff.mp hX).1,dx,sum_congr rfl ord,sum_congr rfl other,sum_const,
    sum_const,smul_eq_mul,smul_eq_mul,card_erase_of_mem hX,four] at cnt
  omega

theorem central_of_three (hj : q.relevant J) (hX : X ∈ q.isolates J)
    (four : (q.terminals J).card = 4) (many : 3 ≤ (q.marked J).card) :
    q.CentralBlock J X := by
  have full := full_of_large hX (fourth_large hj.1 (mem_filter.mp hX).1 four many) four
  refine ⟨hj,hX,full,fun u hu ho edge => ?_⟩
  have h := (missing_marks_of_chord hj.1 hX full hu ho edge).trans (card_le_card
    (show (q.terminals J).erase X \ q.marked J ⊆ q.terminals J \ q.marked J from
      fun _ h => mem_sdiff.mpr
        ⟨(mem_erase.mp (mem_sdiff.mp h).1).2,(mem_sdiff.mp h).2⟩))
  have := card_sdiff_add_card_eq_card (q.mark_terminal_base J)
  omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem three_four_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (four : (q.terminals J).card = 4)
    (many : 3 ≤ (q.marked J).card) : P.localGap A G J ≤ 0 := by
  by_contra! h
  have hr := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).support.shape.focused.rel
  obtain ⟨X,hx'⟩ := card_pos.mp (show 0 < (q.isolates J).card by omega)
  exact h.not_ge (P.central_paid A G hx hq hs hf hsat hp hj hi
    (central_of_three hr hx' four many))

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.three_four_paid
