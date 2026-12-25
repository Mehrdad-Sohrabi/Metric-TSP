import Reservations.SoftTodayConnected

/-!
# Rank after covering the high-degree terminals

If every terminal of degree at least three is marked, those vertices
each have core degree three and all other vertices have degree two.
A spanning heavy tree thus has cycle rank at most one plus half the
number of marks.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}

theorem high_rank (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J))
    (hm : (q.largeEnds J).card ≤ (q.marked J).card) :
    2*q.cycles J ≤ (q.marked J).card+2 := by
  have eq := eq_of_subset_of_card_le (q.mark_large J) hm
  have cap (v) (hv : v ∈ J) :
      q.valence (q.heavyPool J) v ≤ 2 + if v ∈ q.marked J then 1 else 0 := by
    rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)]
    refine le_trans (card_le_card (show J.filter ((q.indexed (q.heavyPool J)).Adj v) ⊆
      usable R.graph J v from fun _ hi => q.indexed_pool_core hj.1 (mem_filter.mp hi).2)) ?_
    split
    next h => rw [(mem_filter.mp h).2.2.2.1]
    next h => rw [largeEnd_degree hj.1 hv (by rwa [← eq])]
  have hd := sum_le_sum cap
  rw [q.valence_sum (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right),sum_add_distrib,sum_const,smul_eq_mul,
    ← card_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show q.marked J ⊆ J from filter_subset _ _)] at hd
  have h₁ := q.basis_card (mem_filter.mp hj.1).1 ht
  have h₂ := q.cycles_eq hj hh
  omega

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

include A in
theorem PriceRemainder.connected_last (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : P.PriceRemainder J) (hi : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    (q.terminals J).card = 3 ∧ (q.marked J).card = 2 ∧
    ((q.cycles J = 1 ∧ P.failures J = 3 ∧ (q.largeEnds J).card = 2) ∨
      (q.cycles J = 2 ∧ 3 ≤ P.failures J ∧ P.failures J ≤ 4 ∧
        (P.failures J = 4 → (q.largeEnds J).card = 2))) := by
  have hj := h.shape.focused.rel
  obtain ⟨ht,hm,r⟩ := PriceRemainder.marked_three P A hx hq h hi hk
  refine ⟨ht,hm,?_⟩
  rcases r with rl|rm|r
  · exact .inl rl
  · exact .inr rm
  obtain ⟨hz,_,hd⟩ := r
  have hb := (mem_filter.mp hj.1).1
  have tree := q.portion_forest A.tree hb
  rw [P.connected_portion A hj hi hk] at tree
  have := high_rank hj (B.basis _ hb) tree (by omega)
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.PriceRemainder.connected_last
