import Reservations.ProposalSingle
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Lower weights in the two-pole estimate -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Real
set_option maxHeartbeats 1500000

def weight (m : ℝ) : ℝ := if m < 0.15 then 0 else if m < 0.25 then 1/4 else 1/3

theorem weight_range (m : ℝ) : 0 ≤ weight m ∧ weight m ≤ 1/3 := by
  unfold weight; split_ifs <;> norm_num

theorem exp_bound (x : ℝ) (hx : 0 ≤ x) :
    (1+x/10)^10 ≤ exp x := by
  apply le_trans (pow_le_pow_left₀ (show 0 ≤ 1+x/10 by linarith)
    (show 1+x/10 ≤ exp (x/10) by linarith only [add_one_le_exp (x/10)]) 10)
  rw [← exp_nat_mul]
  push_cast
  exact exp_le_exp.mpr (by linarith)

theorem low_weight : h 1 ≤ 3 * h 0.15 := by
  have e : 1 ≤ 3*0.15*exp (1-0.15) := by
    linarith only [exp_bound (1-0.15) (by norm_num)]
  unfold h
  have h₀ := mul_le_mul_of_nonneg_right e (exp_pos (-1)).le
  rw [mul_assoc (3*0.15),← exp_add,show (1:ℝ)-0.15 + -1 = -0.15 by norm_num] at h₀
  linarith only [h₀]

theorem high_weight : h 1 ≤ 2 * h 0.25 := by
  have e : 1 ≤ 2*0.25*exp (1-0.25) := by
    linarith only [exp_bound (1-0.25) (by norm_num)]
  unfold h
  have h₀ := mul_le_mul_of_nonneg_right e (exp_pos (-1)).le
  rw [mul_assoc (2*0.25),← exp_add,show (1:ℝ)-0.25 + -1 = -0.25 by norm_num] at h₀
  linarith only [h₀]

theorem weight_lower {e m x : ℝ} (he : 0 ≤ e) (hm : m ≤ 1-e) (hx : m ≤ x)
    (hx' : x ≤ 1+e) (hx0 : 0 ≤ x) (y : ℝ) : weight m * (h x + h y) ≤ h x := by
  have h₁ := clamp he hm hx hx'
  have h₂ := h_max y
  unfold weight
  split_ifs with hl hu
  · rw [zero_mul]
    exact h_nn hx0
  · have h₃ := h_mono (show (0.15:ℝ) ≤ 1 by norm_num) (show m ≤ 1 by linarith) (not_lt.mp hl)
    linarith only [low_weight,h₁,h₂,h₃]
  have h₃ := h_mono (show (0.25:ℝ) ≤ 1 by norm_num) (show m ≤ 1 by linarith) (not_lt.mp hu)
  linarith only [high_weight,h₁,h₂,h₃]

structure Window (e m M x y : ℝ) : Prop where
  he : 0 ≤ e
  floor : m ≤ M
  cap : M ≤ 1-e
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  xmin : m ≤ x
  ymin : m ≤ y
  xmax : x ≤ 1+e
  ymax : y ≤ 1+e
  sum : m + M ≤ x + y

variable {e m M x y : ℝ} (W : Window e m M x y)
include W in
theorem Window.weighted {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a+b) :
    (h x+h y)*(weight m*c) ≤ h x*a + h y*b := by
  have l := weight_lower W.he (W.floor.trans W.cap) W.xmin W.xmax W.x0 y
  have r := weight_lower W.he (W.floor.trans W.cap) W.ymin W.ymax W.y0 x
  rw [add_comm (h y)] at r
  have comb := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (weight_range m).1 (add_nonneg (h_nn W.x0) (h_nn W.y0)))
  linarith only [comb,mul_le_mul_of_nonneg_right l ha,mul_le_mul_of_nonneg_right r hb]

include W in
theorem Window.pair : h m+h M ≤ h x+h y :=
  paired W.he W.floor W.cap W.xmin W.ymin W.xmax W.ymax W.sum

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.Window.weighted
