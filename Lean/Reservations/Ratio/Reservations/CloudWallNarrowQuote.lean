import Reservations.CloudWallMargin
/-! Retain the surplus of the mixed regional quotient and combine it
with the conditional loss outside the two poles. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500

private theorem shift_offset {e A J z : ℝ} (he : 0.282999 ≤ e) (he' : e ≤ 0.4)
    (hz : z ≤ 0.295) (ha : A ≤ e+2*z)
    (ht : threshold (Column.r0:ℝ) ≤ e) (hj : J ≤ (2+e-A)*(e-threshold (Column.r0:ℝ))/2) :
    Score.scale (Column.r0:ℝ) e * J + 0.31*max 0 (e-0.283)*(2-2*z) ≤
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
  have h4 : max 0 (e-0.283)*(2-2*z) ≤ (e-threshold r)*(2+e-A) :=
    mul_le_mul (max_le (sub_nonneg.mpr ht) (by linarith)) (by linarith) (by linarith) (by linarith)
  have h5 := mul_nonneg (show 0 ≤ e-threshold r by linarith) (show 0 ≤ 2+e-A by linarith)
  rw [h1]
  linarith only [h4,mul_le_mul_of_nonneg_right h2 h5,mul_le_mul_of_nonneg_left hj h3]

def residualRate (e z : ℝ) (a : Prop) (D J L : ℝ) :=
  s0*e-savingRate z a*(e/2)+D+J+L+targetFee e z a

private theorem scale_incoming {e : ℝ} (he : 0.282999 ≤ e) (hi : e ≤ 0.312) :
    0.141 ≤ Score.scale (Column.r0:ℝ) e*(e/2) := by
  unfold Score.scale
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  norm_num [Column.r0]
  linarith only [he,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hi)]

theorem narrow_quote {e A J L z d D Q : ℝ} {a : Prop}
    (he : (Column.y:ℝ) < e) (hi : e ≤ 0.312) (hz : 0 ≤ z)
    (hu : z ≤ 0.295) (ha : A ≤ e+2*z) (hd : d ≤ e/2)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hj : threshold (Column.r0:ℝ) ≤ e → J ≤ (2+e-A)*(e-threshold (Column.r0:ℝ))/2)
    (hl : L ≤ 0.13*max 0 (e-0.31))
    (nil : e ≤ threshold (Column.r0:ℝ) → J = 0 ∧ L = 0)
    (bill : Score.scale (Column.r0:ℝ) e*(A-e/2-residualRate e z a D J L+0.375*(e/2-d)) ≤ Q) :
    A + narrowGain e z d a ≤ Q + mixedBill e + D := by
  let r := (Column.r0:ℝ)
  have low : 0.282999 ≤ e := by norm_num [Column.y] at he;linarith only [he]
  have nn : 0 ≤ e := by linarith only [low]
  have h2 : 0.96 ≤ Score.scale r e := by
    unfold Score.scale
    rw [le_div_iff₀ (by linarith)]
    norm_num [r,Column.r0]
    linarith only [hi]
  have h3 : 0 ≤ Score.scale r e := by linarith only [h2]
  have tg := (target_bounds nn hz a).1
  rw [mixedBill,ite_eq_right (by linarith : ¬ e ≤ 0.020),ite_eq_right he.not_ge]
  unfold narrowGain basicGain
  rcases le_total (threshold (Column.r0:ℝ)) e with t|t
  · have h1 : Score.scale r e ≤ 1 := by
      rw [Score.scale,div_le_iff₀ (by linarith)]
      norm_num [threshold,Column.r0] at t
      norm_num [r,Column.r0]
      linarith only [t]
    have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hd)
    have h5 := mul_le_mul_of_nonneg_right h1 (add_nonneg hD tg)
    have h6 : Score.scale r e * L ≤ 0.13*max 0 (e-0.31) :=
      (mul_le_mul_of_nonneg_left hl h3).trans (mul_le_of_le_one_left
        (mul_nonneg (by norm_num) (le_max_left _ _)) h1)
    have h7 := shift_offset low (by linarith) hu ha t (hj t)
    have price := le_max_right (φ*e) (regionPrice r e φ)
    unfold regionPrice at price ⊢
    unfold residualRate s0 at bill
    unfold r at h4 h5 h6 price
    linarith only [price,h4,h5,h6,h7,bill,mul_le_mul_of_nonneg_right
      (scale_incoming low hi) (saving_nn z a)]
  have h1 : 1 ≤ Score.scale r e := by
    rw [Score.scale,le_div_iff₀ (by linarith)]
    norm_num [threshold,Column.r0] at t
    norm_num [r,Column.r0]
    linarith only [t]
  let X := A-e/2-residualRate e z a D J L+0.375*(e/2-d)
  have q : X ≤ Q := by
    rcases le_total X 0 with g|g
    · exact g.trans hQ
    exact (le_mul_of_one_le_left g h1).trans bill
  have upper := t.trans mix_threshold.2.1
  rw [max_eq_left (sub_nonpos.mpr upper),max_eq_left (by linarith : e-0.31 ≤ 0)]
  obtain ⟨j,l⟩ := nil t
  unfold X residualRate s0 at q
  rw [j,l] at q
  linarith only [q,le_max_left (φ*e) (regionPrice (Column.r0:ℝ) e φ),hd,
    mul_nonneg (saving_nn z a) (show 0 ≤ e/2-0.141 by linarith only [low])]

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.narrow_quote
