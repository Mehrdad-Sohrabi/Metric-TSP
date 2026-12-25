import Reservations.RegionalRecovery

/-!
# From expected child credits to the regional targets
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset
set_option maxHeartbeats 1300000

theorem Payoff.first {z x Y : ℝ} (p : Payoff false 0.53 z x Y)
    (hz : 0 < z) (hz' : z ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 2/3) :
    τ z+extra z-(φ-1/2)*x ≤ 3/4*cr .first*z*Y := by
  obtain ⟨j,hj,h⟩ := p
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  refine (first_scalar hz hz' hx hx' a b).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (cr_pos .first) hz.le)]

theorem third_nonneg {e : ℝ} (a : 1 ≤ e) (b : e ≤ 2) : 0 ≤ thirdRate e :=
  div_nonneg (cr_pos .high) (third_pos a b).le

theorem Payoff.third {e z x Y : ℝ} (p : Payoff false (thirdBeta e) z x Y)
    (he : 1 ≤ e) (he' : e ≤ 2) (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 7/6) :
    τ z+extra z-(z-τ z)/2-(φ-1/2)*x ≤ 3/4*thirdRate e*z*Y := by
  obtain ⟨j,hj,h⟩ := p
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  refine (third_scalar he he' hz hz' hx hx' a b).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (third_nonneg he he') hz.le)]

theorem Payoff.mixed {z x Y : ℝ} (p : Payoff true 0.516 z x Y)
    (hz : 0 < z) (hz' : z ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ maxX .mixed)
    (two : Bool) (ht : applies .mixed two z) :
    demand .mixed two z x ≤ 3/4*cr .mixed*z*Y := by
  obtain ⟨j,hj,h⟩ := p
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  refine (mixed_scalar hz hz' hx hx' ht a b).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (cr_pos .mixed) hz.le)]

theorem factor_bounds (z : ℝ) : 0.9661 ≤ factor .mixed z ∧ factor .mixed z ≤ 1 := by
  unfold factor
  split_ifs <;> norm_num

theorem Payoff.ordinary {z x Y : ℝ} (p : Payoff true 0.516 z x Y)
    (hz : 0 < z) (hz' : z ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ maxX .mixed)
    (hY : 0 ≤ Y) : price .mixed z x ≤ 3/4*(cr .mixed/0.9661)*z*Y := by
  have h := p.mixed hz hz' hx hx' false (by simp [applies])
  simp only [demand,Bool.false_eq_true,ite_false] at h
  have cap : 0 ≤ capPrice .mixed z := by unfold capPrice; split_ifs <;> norm_num
  rcases le_total 0 (price .mixed z x) with pos|neg
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 0.9661)
    rw [show 0.9661*(3/4*(cr .mixed/0.9661)*z*Y) = 3/4*cr .mixed*z*Y by ring]
    linarith only [h,mul_nonneg cap hx,mul_le_mul_of_nonneg_right (factor_bounds z).1 pos]
  · have c := cr_pos .mixed
    exact neg.trans (by positivity)

end Reservations.Exterior.Controls.Region
