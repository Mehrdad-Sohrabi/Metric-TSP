import Reservations.PathEndChoice

/-!
# Section 6.3, combining the two replies with the true endpoint bill

The signed comparison retains the earlier, two-color promise. The
second promise uses reduced weights even in a block with an edit.
The worst case after counting the surviving credit is two blocked ends.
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

open Paths.Polygon.Problem (ζ)

namespace EditJump
theorem at_most_two (z : q.EditJump H J U) (G : Edges n) : z.oddEnds G ≤ 2 := by
  unfold oddEnds oddEnd
  split_ifs <;> norm_num
end EditJump

namespace RegionalDirections
variable {B : q.BlockTrees} {T : Labels q.final.card} (A : RegionalDirections B T) (G : Edges n)

def editExcess (J : Finset (Piece n)) := ∑ U ∈ J ∩ A.edits G, (cutSum x U - 2)

theorem editExcess_nn (hx : x ∈ subtourLP n) (J : Finset (Piece n)) : 0 ≤ A.editExcess G J :=
  sum_nonneg fun _ hu => R.child_excess hx (q.final_sub (q.ordinary_final
    (A.blocked_info G (A.edits_sub G (mem_inter.mp hu).2)).1))

end RegionalDirections

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def reserveCost := 2*(Column.f:ℝ)+Column.fH+Column.theta

def reduced (A : RegionalDirections B P.tree) (G : Edges n) (J : Finset (Piece n)) :=
  (A.blockBill G J).unblocked - (A.blockBill G J).dPlus - A.editExcess G J

def offer (J : Finset (Piece n)) := max
  (P.improved A G J - 2*(Column.B:ℝ)*(J ∩ A.edits G).card)
  ((P.reduced A G J - reserveCost*(J ∩ A.edits G).card)/3 +
    (1-(Column.theta:ℝ)-Column.rho-2*(Column.B:ℝ))*(J ∩ A.edits G).card)

def pendingGap (J : Finset (Piece n)) :=
  ζ*P.reduced A G J + (Column.B:ℝ)*(J ∩ A.edits G).card - P.prior A G J - P.offer A G J

theorem no_edit (hx : x ∈ subtourLP n)
    (he : ¬(J ∩ A.edits G).Nonempty) : P.offer A G J = P.improved A G J := by
  rw [offer,reduced,RegionalDirections.editExcess,not_nonempty_iff_eq_empty.mp he,
    card_empty,Nat.cast_zero,sum_empty,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero,sub_zero,add_zero]
  refine max_eq_left (le_trans ?_ (P.base_le_improved A G J))
  rw [allowance,ite_eq_right he,RegionalDirections.blockBill]
  by_cases hj : J ∈ q.cyclic
  · rw [dite_eq_left hj,ite_eq_left hj]
    exact div_le_div_of_nonneg_right ((sub_le_self _ ((A.blocks J hj).bypass_nonnegative G)).trans
      ((A.blocks J hj).positive_le G hx hj)) (by norm_num)
  simp [hj,TestBill.empty,TestBill.unblocked]

theorem offer_algebra {r w a e y : ℝ}
    (hr : 0 ≤ r) (hh : e ≤ 2)
    (h₁ : r*a ≤ y) (h₂ : r*(1-(Column.theta:ℝ)-Column.rho + w/3) ≤ y)
    (x : ℝ) (hw : x ≤ w + (4-e)*(Column.f:ℝ) + Column.fH + Column.theta) :
    r*max (a-2*(Column.B:ℝ)) ((x-reserveCost)/3 +
      (1-(Column.theta:ℝ)-Column.rho-2*(Column.B:ℝ))) + r*(Column.B:ℝ)*e ≤ y := by
  have hb : (Column.f:ℝ)/3 ≤ Column.B := by
    unfold Column.B
    push_cast
    have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
    have hz := third_difference.1
    unfold Paths.Polygon.Problem.ζ at hz
    linarith only [mul_le_mul_of_nonneg_left hz hf]
  have h := mul_le_mul_of_nonneg_left (show
      (x-reserveCost)/3 + (1-(Column.theta:ℝ)-Column.rho-2*(Column.B:ℝ)) +
        (Column.B:ℝ)*e ≤ 1-(Column.theta:ℝ)-Column.rho + w/3 by
      unfold reserveCost
      linarith only [hw,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hb)]) hr
  rw [mul_max_of_nonneg _ _ hr,← max_add_add_right]
  exact max_le (by linarith only [h₁,mul_le_mul_of_nonneg_left hh (mul_nonneg hr Schedules.quoted_B_nn)]) (by linarith only [h,h₂])

theorem respond (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) :
    ∃ D : P.Decision A G J, R.price*P.improved A G J ≤ P.credit J D.kit ∧
      R.price*P.offer A G J + R.price*(Column.B:ℝ)*D.ends ≤ P.credit J D.kit := by
  by_cases he : (J ∩ A.edits G).Nonempty
  · obtain ⟨U,hu⟩ := he
    obtain ⟨hc,ho,_,_⟩ := A.edited_test G hj hu
    have hh := A.edited_here G hj hu
    rw [RegionalDirections.blockedIn,dite_eq_left hc] at hh
    obtain ⟨p,hp⟩ := (mem_filter.mp hh).2.2
    obtain ⟨_,_,t,a,_⟩ := q.options_mem.mp ((A.blocks J hc).dirs.tests_sub _ hp)
    let tree := P.atTree hj
    obtain ⟨y⟩ := q.min_jump hc tree a
    obtain ⟨D,h₁,h₂,h₃⟩ := P.end_choice A G hx hq ha hc hu a y
    have h := (A.blocks J hc).edit_loss G y hx hq hc tree a ho (ha J hc) hp
    have heq : J ∩ A.edits G = {U} :=
      eq_singleton_iff_unique_mem.mpr ⟨hu,fun _ h' => card_le_one.mp (A.one_per_block G hj) _ h' _ hu⟩
    refine ⟨D,h₁,?_⟩
    rw [offer,reduced,RegionalDirections.editExcess,heq,card_singleton,Nat.cast_one,
      sum_singleton,mul_one,mul_one,mul_one,RegionalDirections.blockBill,dite_eq_left hc]
    exact offer_algebra (d.positive R.level).le (h₃.trans (y.at_most_two G)) h₁ h₂ _
      (by linarith only [h,mul_le_mul_of_nonneg_right h₃ (show (0:ℝ) ≤ Column.f from Incidence.paperPolicy.nonneg)])
  obtain ⟨D,h⟩ := P.achieve A G hx hq ha hj
  refine ⟨D,h,?_⟩
  rw [P.no_edit A G hx he,D.unedited he,mul_zero,add_zero]
  exact h

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.respond
