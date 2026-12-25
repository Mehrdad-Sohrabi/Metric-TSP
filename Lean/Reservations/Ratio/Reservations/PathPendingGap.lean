import Reservations.PathMixedOffer

/-!
# Local consequences of the signed Section 6.3 comparison

An edited or unedited block can leave a strictly positive balance only
if all of the following happen at once: high conflict, a large total
witness weight, a high-priced prescribed predecessor, and insufficient
average predecessor savings. These tests refer to the actual decisions.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

open Paths.Polygon.Problem (ζ ρ)
namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem former_gap (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) :
    P.pendingGap A G J + ζ*A.editExcess G J ≤ P.extraNeeded A G J := by
  have h := P.block_gain A G hx hj
  have h₁ := P.needed_gap A G hx hq ha hj
  have h₂ : P.improved A G J - 2*(Column.B:ℝ)*(J ∩ A.edits G).card ≤
      P.offer A G J := le_max_left _ _
  rw [pendingGap,reduced]
  linarith only [h,h₁,h₂]

theorem signed_limit (J) :
    P.pendingGap A G J ≤ (ζ-1/3)*(P.reduced A G J -
      reserveCost*(J ∩ A.edits G).card) - P.prior A G J := by
  have h₁ : (P.reduced A G J - reserveCost*(J ∩ A.edits G).card)/3 +
      (1-(Column.theta:ℝ)-Column.rho-2*(Column.B:ℝ))*(J ∩ A.edits G).card ≤
      P.offer A G J := le_max_right _ _
  have h₂ := mul_le_mul_of_nonneg_right bypass_floor
    (Nat.cast_nonneg (α:=ℝ) (J ∩ A.edits G).card)
  rw [pendingGap]
  unfold reserveCost at *
  linarith only [h₁,h₂]

theorem high_price (hx : x ∈ subtourLP n) (hc : J ∈ q.cyclic)
    (h : 0 < P.pendingGap A G J) :
    ∃ e ∈ B.heavy J, 0 < (A.blocks J hc).predecessorWeight G e ∧
      ρ+1/3-ζ < S.book.premium (P.labels e) := by
  by_contra! hm
  have pre : (ζ-1/3)*(A.blockBill G J).unblocked ≤ P.prior A G J := by
    rw [RegionalDirections.blockBill,dite_eq_left hc,prior,RegionalDirections.priorAt,dite_eq_left hc,
      (A.blocks J hc).positive_total G hx hc,mul_sum,OrientedBlock.preSaving]
    refine sum_le_sum fun e he => ?_
    have hw : 0 ≤ (A.blocks J hc).predecessorWeight G e :=
      ite_nonneg (le_max_left _ _) le_rfl
    rcases hw.eq_or_lt with eq|hp
    · simp [← eq,OrientedBlock.priorGain]
    unfold OrientedBlock.priorGain
    rw [mul_comm (ζ-1/3)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm e he hp,min_le_right ρ (S.book.premium (P.labels e))]) hw
  have he : 0 ≤ reserveCost := by norm_num [reserveCost,Column.f,Column.fH,Column.theta]
  have hm' : 0 ≤ (A.blockBill G J).dPlus := by
    rw [RegionalDirections.blockBill,dite_eq_left hc]
    exact (A.blocks J hc).bypass_nonnegative G
  have hs : P.reduced A G J - reserveCost*(J ∩ A.edits G).card ≤
      (A.blockBill G J).unblocked := by
    rw [reduced]
    linarith only [hm',A.editExcess_nn G hx J,mul_nonneg he (Nat.cast_nonneg (α:=ℝ) (J ∩ A.edits G).card)]
  exact h.not_ge ((P.signed_limit A G J).trans (sub_nonpos.mpr
    ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr third_difference.1)).trans pre)))

def outstanding (J : Finset (Piece n)) : Prop :=
  P.difficult A G J ∧
  P.prior A G J < (ζ-1/3)*(P.reduced A G J - reserveCost*(J ∩ A.edits G).card) ∧
  ∃ hc : J ∈ q.cyclic, ∃ e ∈ B.heavy J,
    0 < (A.blocks J hc).predecessorWeight G e ∧ ρ+1/3-ζ < S.book.premium (P.labels e)

theorem outstanding_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) (h : 0 < P.pendingGap A G J) :
    P.outstanding A G J := by
  have hd : P.difficult A G J := by
    by_contra hn
    have hf := P.former_gap A G hx hq ha hj
    rw [extraNeeded,ite_eq_right hn] at hf
    exact (add_pos_of_pos_of_nonneg h (mul_nonneg zeta_nn (A.editExcess_nn G hx J))).not_ge hf
  exact ⟨hd,sub_pos.mp (h.trans_le (P.signed_limit A G J)),hd.1,P.high_price A G hx hd.1 h⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.outstanding_of_pos
