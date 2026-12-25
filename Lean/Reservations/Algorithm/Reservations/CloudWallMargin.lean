import Reservations.CloudWallGap

/-! Use the unspent mean on the off-pole children to determine the
actual uncovered part of the selective target charge. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

def cutAt (a : Prop) : ℝ := if a then 0.335 else 0.29
def targetFee (e z : ℝ) (a : Prop) := if a then 0.0339 * min 0.366 (e/2+z) else 0
def bRate (z : ℝ) (a : Prop) := 0.112*(0.156+z)/cutAt a
def savingRate (z : ℝ) (a : Prop) :=
  if z ≤ 0.115 then max 0 (min (0.214-1.85*z) (0.107-bRate z a)) else 0

def basicGain (e z d : ℝ) (a : Prop) :=
  0.31*max 0 (e-0.283)*(2-2*z) - 0.13*max 0 (e-0.31) +
  0.36*(e/2-d) + 0.141*savingRate z a

def narrowGain (e z d : ℝ) (a : Prop) := basicGain e z d a - targetFee e z a

theorem target_bounds {e z : ℝ} (he : 0 ≤ e) (hz : 0 ≤ z) (a : Prop) :
    0 ≤ targetFee e z a ∧ targetFee e z a ≤ 0.0339*0.366 := by
  unfold targetFee
  split
  · constructor
    · exact mul_nonneg (by norm_num) (le_min (by norm_num) (by linarith))
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  norm_num

theorem saving_nn (z : ℝ) (a : Prop) : 0 ≤ savingRate z a :=
  ite_nonneg (le_max_left _ _) le_rfl

theorem basic_floor {e z d : ℝ} (hz : z ≤ 0.295) (a : Prop) :
    0.30 * max 0 (e-0.283) + 0.36*(e/2-d) + 0.141*savingRate z a ≤ basicGain e z d a := by
  unfold basicGain
  linarith only [max_le_max (le_refl (0:ℝ)) (show e-0.31 ≤ e-0.283 by linarith),
    mul_nonneg (le_max_left (0:ℝ) (e-0.283)) (sub_nonneg.mpr hz),le_max_left 0 (e-0.283)]

theorem basic_nn {e z d : ℝ} (hz : z ≤ 0.295) (hd : d ≤ e/2) (a : Prop) :
    0 ≤ basicGain e z d a := by
  linarith only [basic_floor (e:=e) (d:=d) hz a,le_max_left 0 (e-0.283),saving_nn z a,hd]

end Reservations.Exterior.Controls.Region
