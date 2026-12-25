import Reservations.PathHalfPrize
import Reservations.PathChordGap

/-!
# Section 6.3, absorbing the price gap on low-conflict blocks

Use the larger guaranteed credit of the thirds response and the
two-color response after the edit. This pays the entire price gap
with arbitrary successor and predecessor prices when outward-chord
witnesses account for at most 28 percent of the eligible weight.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route Paths.Polygon.Problem
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def improved (J : Finset (Piece n)) :=
  if J ∈ q.cyclic then max (P.allowance A G J) (P.withHalves A G J) else P.allowance A G J

def scope (J : Finset (Piece n)) :=
  if (J ∩ A.edits G).Nonempty then
    max 0 ((A.blockBill G J).unblocked - (A.blockBill G J).dPlus)
  else q.eligibleSum (q.portion P.tree J) J G

def difficult (J : Finset (Piece n)) :=
  J ∈ q.cyclic ∧ ¬P.modest A G J ∧
    0.28*P.scope A G J < q.chordWeight (q.portion P.tree J) J G

def extraNeeded (J : Finset (Piece n)) :=
  if P.difficult A G J then
    P.needed A G J + P.allowance A G J - P.improved A G J else 0

theorem base_le_improved (J) : P.allowance A G J ≤ P.improved A G J := by
  rw [improved]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem achieve (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) :
    ∃ D : P.Decision A G J, R.price*P.improved A G J ≤ P.credit J D.kit := by
  rw [improved]
  split
  next hc =>
    rcases le_total (P.allowance A G J) (P.withHalves A G J) with h|h
    · rw [max_eq_right h]
      exact P.attain_halves A G hx hq ha hc
    rw [max_eq_left h]
    exact P.propose A G hx hj
  exact P.propose A G hx hj

theorem small_chords (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (h : q.chordWeight (q.portion P.tree J) J G ≤ 0.28*P.scope A G J) :
    P.needed A G J + P.allowance A G J ≤ P.improved A G J := by
  rw [improved,ite_eq_left hj]
  rw [scope] at h
  by_cases he : (J ∩ A.edits G).Nonempty
  · rw [ite_eq_left he] at h
    have hg : 0 ≤ P.prior A G J := by
      rw [prior,RegionalDirections.priorAt,dite_eq_left hj]
      exact (A.blocks J hj).pre_nonnegative G S.book P.labels
    rcases le_total 0 ((A.blockBill G J).unblocked - (A.blockBill G J).dPlus) with hm|hm
    · rw [max_eq_right hm] at h
      refine le_trans ?_ (le_max_right _ _)
      rw [needed,ite_eq_left he,allowance,ite_eq_left he,withHalves,ite_eq_left he]
      linarith only [edited_gap hm hg h]
    refine le_trans ?_ (le_max_left _ _)
    rw [needed,ite_eq_left he]
    have hc : 0 ≤ 2*(Column.f:ℝ)+Column.fH+Column.theta :=
      by norm_num [Column.f,Column.fH,Column.theta]
    exact add_le_of_nonpos_left ((sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos zeta_nn (sub_nonpos.mpr (hm.trans hc))).trans hg)))
  rw [ite_eq_right he] at h
  refine le_trans ?_ (le_max_right _ _)
  rw [needed,ite_eq_right he,dite_eq_left hj,allowance,ite_eq_right he,ite_eq_left hj,
    withHalves,ite_eq_right he,RegionalDirections.blockBill,dite_eq_left hj]
  exact unedited_gap (q.test_eligible_nn _ _ _) ((A.blocks J hj).bypass_nonnegative G) h
    ((A.blocks J hj).premium_gap G S.book P.labels hx hj)

theorem needed_gap (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) :
    P.needed A G J + P.allowance A G J ≤ P.improved A G J + P.extraNeeded A G J := by
  rw [extraNeeded]
  split
  · exact le_of_eq (by ring)
  next hn =>
    rw [add_zero]
    by_cases hm : P.modest A G J
    · exact (add_le_of_nonpos_left (P.modest_gain A G hx hq hj ha hm)).trans
        (P.base_le_improved A G J)
    have hc : J ∈ q.cyclic := by_contra fun h => hm (fun h' => (h h').elim)
    exact P.small_chords A G hx hc (le_of_not_gt fun h => hn ⟨hc,hm,h⟩)

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.needed_gap
