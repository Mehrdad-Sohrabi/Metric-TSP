import Reservations.MixedHeadLedger
import Reservations.HeadT1Joint

/-!
# The mixed fee at a remaining child
The additional charge uses the strict interval in the printed table.
Every candidate toll, including the mixed increment, is accounted for
inside the same joint allowance as the path and continuation terms.
-/
noncomputable section
namespace Reservations.HeadPole
open Finset TSPGap RecursiveTSP Exterior.Controls.Region
open Bands.Region.Schedule
open scoped Classical
set_option maxHeartbeats 3000000

theorem fee_both {b : ℝ} (hb : b ≤ 1) (r : ℝ) :
    fee true b r = (Column.toll:ℝ)*max 0 (r-Column.fixed) +
      (surcharge r b + mixed r b) := by
  have h : 0 < charge true b ↔ 0.45 < b ∧ b < 0.86 := by
    unfold charge chargeL
    simp only [ite_true]
    split_ifs <;> constructor <;> intro hh <;> first | linarith | exact ⟨by linarith,by linarith⟩
  unfold fee surcharge unused slope s0 mixed
  rw [phi_eq,max_eq_right (sub_nonneg.mpr hb),if_congr h rfl rfl]
  ring

theorem fee_plain_le {r b : ℝ} (hr : 0 ≤ r) (hb : b ≤ 1) :
    (Column.cQ:ℝ)*fee false b r ≤ (Column.cStar:ℝ)*fee true b r := by
  rw [fee_both hb]
  have he : fee false b r =
      (Column.toll:ℝ)*max 0 (r-Column.fixed) + surcharge r b := by
    rw [Bands.Schedules.fee_false]
    unfold surcharge unused slope s0
    rw [phi_eq,max_eq_right (sub_nonneg.mpr hb)]
  rw [he,← add_assoc]
  refine (mul_le_mul_of_nonneg_right cQ_le_star (add_nonneg
    (mul_nonneg (by norm_num [Column.toll]) (le_max_left _ _)) (surcharge_nn hr b))).trans ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mixed_nonneg _ _)) toll_nn

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)

theorem toll_plain_le :
    (Column.cQ:ℝ)*L.childToll false P ≤ (Column.cStar:ℝ)*L.childToll true P := by
  unfold Bands.Schedules.childToll
  split
  · rw [mul_sum,mul_sum]
    refine sum_le_sum fun U hU => fee_plain_le ?_ (mem_filter.mp hU).2.2.2.le
    have hu := L.candidate_child P hU
    rw [child_excess_eq P hu]
    exact P.child_excess hx hu
  simp

theorem toll_mixed_le :
    (Column.cStar:ℝ)*L.childToll true P ≤ ∑ U ∈ (L.localPlan P).final,
      (Child.tollTerm (Grid.excess x U) +
        (Column.cStar:ℝ)*deductions (Grid.excess x U) (P.outer U)) := by
  have hd : ∀ U ∈ (L.localPlan P).final, 0 ≤ Child.tollTerm (Grid.excess x U) +
      (Column.cStar:ℝ)*deductions (Grid.excess x U) (P.outer U) := by
    intro U hU
    have hu := (L.localPlan P).final_sub hU
    refine add_nonneg (Bands.Schedules.tollTerm_nn _) (mul_nonneg toll_nn (deductions_nonneg ?_ _))
    rw [child_excess_eq P hu]
    exact P.child_excess hx hu
  unfold Bands.Schedules.childToll
  split
  · rw [mul_sum]
    have hs : (L.localPlan P).candidates ⊆ (L.localPlan P).final := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun U hU _ => hd U hU))
    refine sum_le_sum fun U hU => ?_
    rw [fee_both (mem_filter.mp hU).2.2.2.le,Child.tollTerm,deductions,
        ite_eq_left (L.candidate_small P hU),ite_eq_left (L.candidate_small P hU)]
    exact le_of_eq (by ring)
  · rw [mul_zero]
    exact sum_nonneg hd

theorem toll_joint :
    (Column.cStar:ℝ)*L.childToll true P + ∑ U ∈ (L.localPlan P).final, jointDue P U ≤
      ∑ U ∈ (L.localPlan P).final, (Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  refine (add_le_add (toll_mixed_le L P) le_rfl).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  have h := child_joint P hx ((L.localPlan P).final_sub hU)
  unfold nonpath at h
  unfold jointDue
  dsimp only at h ⊢
  linarith only [h]

end Reservations.HeadPole
#print axioms Reservations.HeadPole.toll_joint
