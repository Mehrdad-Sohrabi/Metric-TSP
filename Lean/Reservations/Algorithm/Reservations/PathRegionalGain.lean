import Reservations.PathWeightGains

/-!
# Lemma 6.3, exact allocation of bypass credits and price gaps

The two blocked ends of each bypass are charged as if both their
witnesses were lost. The result therefore makes available the other
two end allowances, the high-end allowance and the missing incidence.
Every unedited block retains its third-share credit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def prior (J) := A.priorAt G S.book P.labels J

def needed (J) :=
  if (J ∩ A.edits G).Nonempty then
    ζ*((A.blockBill G J).unblocked - (A.blockBill G J).dPlus -
      (2*(Column.f:ℝ)+Column.fH+Column.theta)) - P.prior A G J
  else if hc : J ∈ q.cyclic then
    (A.blocks J hc).premiumRemainder G S.book P.labels - ζ*(A.blockBill G J).dPlus
  else 0

def remainingGain := ∑ J ∈ q.blocks.blocks, P.needed A G J

theorem block_gain (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) :
    ζ*((A.blockBill G J).unblocked - (A.blockBill G J).dPlus) +
      3*(Column.B:ℝ)*(J ∩ A.edits G).card ≤
      P.allowance A G J + P.prior A G J + P.needed A G J := by
  rw [allowance,needed]
  by_cases he : (J ∩ A.edits G).Nonempty
  · have e := le_antisymm (A.one_per_block G hj) (one_le_card.mpr he)
    rw [ite_eq_left he,ite_eq_left he,e,Nat.cast_one]
    linarith only [bypass_floor]
  rw [ite_eq_right he,ite_eq_right he,not_nonempty_iff_eq_empty.mp he,card_empty,
    Nat.cast_zero,mul_zero,add_zero,prior,RegionalDirections.priorAt,RegionalDirections.blockBill]
  by_cases hc : J ∈ q.cyclic
  · rw [ite_eq_left hc,dite_eq_left hc,dite_eq_left hc,dite_eq_left hc]
    exact (A.blocks J hc).regular_gain G S.book P.labels hx hc
  simp [hc,TestBill.empty,TestBill.unblocked]

theorem region_gain (hx : x ∈ subtourLP n) :
    ζ*((A.regionBill G).unblocked - (A.regionBill G).dPlus) +
      3*(Column.B:ℝ)*(A.edits G).card ≤
      (∑ J ∈ q.blocks.blocks, P.allowance A G J) + P.previous A G + P.remainingGain A G := by
  have h := sum_le_sum (s := q.blocks.blocks) fun J hj => P.block_gain A G hx hj
  have hs : A.edits G ⊆ q.ordinary :=
    fun _ hu => (A.blocked_info G (A.edits_sub G hu)).1
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,
    q.ord_count hs,TestBill.unblocked] at h
  simp only [RegionalDirections.regionBill,TestBill.total,TestBill.unblocked,previous,
    RegionalDirections.preSaving,remainingGain]
  exact h

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.region_gain
