import Reservations.CloudWallTariff

/-! Retain the surplus of the mixed regional quotient and combine it
with the conditional loss outside the two poles. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500

def retainedGain (e z d : ℝ) :=
  0.31*(e-0.283)*(2-2*z)-0.13*(e-0.31)+0.45*(e/2-d)

private theorem shift_offset {e A J z : ℝ} (he : 0.312 ≤ e) (he' : e ≤ 0.4)
    (hz : z ≤ 0.266) (ha : A ≤ e+2*z)
    (hj : J ≤ (2+e-A)*(e-threshold (Column.r0:ℝ))/2) :
    Score.scale (Column.r0:ℝ) e * J + 0.31*(e-0.283)*(2-2*z) ≤
      (1-Score.scale (Column.r0:ℝ) e)*(2+e-A) := by
  let r := (Column.r0:ℝ)
  have hr : 2.49 ≤ r := by norm_num [r,Column.r0]
  have hden : 0 < 4+e := by linarith
  have h1 : 1-Score.scale r e = (1+r)/(4+e)*(e-threshold r) := by
    have hp : 0 < 1+r := by linarith
    unfold Score.scale threshold
    field_simp
    ring
  have h2 : 0.31 ≤ (1+r)/(4+e)-Score.scale r e/2 := by
    unfold Score.scale
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_right hr (show 0 ≤ e by linarith)]
  have h3 : 0 ≤ Score.scale r e :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  have t : threshold r ≤ 0.283 := mix_threshold.2.1
  have h4 : (e-0.283)*(2-2*z) ≤ (e-threshold r)*(2+e-A) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h5 := mul_nonneg (show 0 ≤ e-threshold r by linarith) (show 0 ≤ 2+e-A by linarith)
  rw [h1]
  linarith only [h4,mul_le_mul_of_nonneg_right h2 h5,mul_le_mul_of_nonneg_left hj h3]

theorem retained_quote {e A J L z d D Z Q : ℝ} (he : 0.312 ≤ e) (hi : e ≤ 0.4)
    (hz : z ≤ 0.266) (ha : A ≤ e+2*z) (hd : d ≤ e/2)
    (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hj : J ≤ (2+e-A)*(e-threshold (Column.r0:ℝ))/2)
    (hl : L ≤ 0.13*(e-0.31))
    (bill : Score.scale (Column.r0:ℝ) e*(A-e/2-(s0*e+D+J+L+Z)+(e/2-d)/2) ≤ Q) :
    A + retainedGain e z d ≤ Q + mixedBill e + Z + D := by
  let r := (Column.r0:ℝ)
  have h1 : Score.scale r e ≤ 1 := le_of_not_gt fun h => by
    unfold Score.scale at h
    rw [lt_div_iff₀ (by linarith)] at h
    norm_num [r,Column.r0] at h
    linarith only [he,h]
  have h2 : 0.90 ≤ Score.scale r e := by
    unfold Score.scale
    rw [le_div_iff₀ (by linarith)]
    norm_num [r,Column.r0]
    linarith only [hi]
  have h3 : 0 ≤ Score.scale r e := by linarith only [h2]
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hd)
  have h5 := mul_le_mul_of_nonneg_right h1 (add_nonneg hD hZ)
  have h6 : Score.scale r e * L ≤ 0.13*(e-0.31) :=
    (mul_le_mul_of_nonneg_left hl h3).trans (mul_le_of_le_one_left (by linarith) h1)
  have h7 := shift_offset he hi hz ha hj
  rw [mixedBill,ite_eq_right (by linarith : ¬ e ≤ 0.020),
    ite_eq_right (show ¬ e ≤ (Column.y:ℝ) by norm_num [Column.y];linarith only [he])]
  have price := le_max_right (φ*e) (regionPrice r e φ)
  unfold regionPrice at price ⊢
  unfold retainedGain
  unfold s0 at bill
  unfold r at h4 h5 h6 price
  linarith only [price,h4,h5,h6,h7,bill]

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.retained_quote
