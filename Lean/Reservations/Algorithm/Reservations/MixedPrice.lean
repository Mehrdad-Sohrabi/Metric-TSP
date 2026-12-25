import Reservations.MixedOffset
import Reservations.IntermediatePrice

/-!
# Converting the mixed quotient to the regional price

The adjusted multiplier works through 0.24. Up to the parent cutoff
we retain its factor in the lower bound. Above that cutoff the
selective formula uses the original multiplier.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

def mixedBill (e : ℝ) :=
  if e ≤ 0.020 then earlyPrice e
  else if e ≤ (Column.y:ℝ) then φ*e
  else max (φ*e) (regionPrice (Column.r0:ℝ) e φ)

def mixedExtra (e z : ℝ) :=
  if e ≤ 0.24 then 0 else if e ≤ (Column.y:ℝ) then 0.0339*(2+e) else z

theorem scale_at {e r : ℝ} (h : 0 ≤ e) (hr : 0 ≤ r) :
    1 ≤ Score.scale r e ↔ e ≤ threshold r := by
  rw [Score.scale,threshold,le_div_iff₀ (by linarith),le_div_iff₀ (by linarith)]
  constructor <;> intro hh <;> linarith only [hh]

theorem middle_paid {e A D Q : ℝ} (he : 0.020 < e) (hy : e ≤ (Column.y:ℝ))
    (ha : A ≤ 2+e) (hd : 0 ≤ D) (hq : 0 ≤ Q) (z : ℝ)
    (bound : Score.scale (0.9661*Column.r0) e * (A-e/2-(s0*e+D)) ≤ Q) :
    A ≤ Q+mixedBill e+mixedExtra e z+D := by
  have h0 : 0 ≤ e := by linarith
  have hq' : 0.9661 ≤ Score.scale (0.9661*Column.r0) e := by
    have h1 := (scale_at h0 (by norm_num [Column.r0] : 0 ≤ (Column.r0:ℝ))).mpr
      (hy.trans mix_threshold.1)
    unfold Score.scale at *
    rw [mul_assoc, mul_div_assoc]
    linarith only [h1]
  rw [mixedBill,ite_eq_right (not_le_of_gt he),ite_eq_left hy,mixedExtra]
  rw [← sub_sub] at bound
  by_cases h : e ≤ 0.24
  · have hs : 1 ≤ Score.scale (0.9661*Column.r0) e :=
      (scale_at h0 (by norm_num [Column.r0] : 0 ≤ 0.9661*(Column.r0:ℝ))).mpr
        (h.trans (by norm_num [threshold,Column.r0]))
    have hh := spend_full hs hq bound
    rw [ite_eq_left h]
    unfold s0 at hh
    linarith only [hh]
  · rw [ite_eq_right h,ite_eq_left hy]
    have hb : 0 ≤ φ*e := mul_nonneg (by norm_num [φ]) h0
    rcases le_total (A-e/2-s0*e-D) 0 with h'|h'
    · unfold s0 at h'
      linarith only [h0,h',hq]
    · have hh := (mul_le_mul_of_nonneg_right hq' h').trans bound
      unfold s0 at hh
      linarith only [hh,hb,hd,ha]

theorem above_paid {e A D Q Z J L : ℝ} (he : (Column.y:ℝ) < e) (he' : e ≤ 0.4)
    (ha : A ≤ 2+e) (hd : 0 ≤ D) (hq : 0 ≤ Q) (hz : 0 ≤ Z)
    (small : e ≤ threshold (Column.r0:ℝ) → J = 0 ∧ L = 0)
    (large : threshold (Column.r0:ℝ) ≤ e →
      J ≤ (2+e-A)*(e-threshold (Column.r0:ℝ))/2 ∧
      L ≤ 0.29*(e-threshold (Column.r0:ℝ))*(2+e-A))
    (bound : Score.scale (Column.r0:ℝ) e*(A-e/2-(s0*e+D+J+L+Z)) ≤ Q) :
    A ≤ Q+mixedBill e+Z+D := by
  have h0 : 0.28 ≤ e := (by norm_num [Column.y] : 0.28 ≤ (Column.y:ℝ)).trans he.le
  rw [mixedBill,ite_eq_right (by linarith : ¬ e ≤ 0.020),ite_eq_right (not_le_of_gt he)]
  rw [show A-e/2-(s0*e+D+J+L+Z) = A-e/2-(s0*e+Z)-D-J-L by ring] at bound
  rcases le_total e (threshold (Column.r0:ℝ)) with h|h
  · obtain ⟨hJ,hL⟩ := small h
    rw [hJ,hL,sub_zero,sub_zero] at bound
    have hh := spend_full ((scale_at (by linarith : 0 ≤ e)
      (by norm_num [Column.r0] : 0 ≤ (Column.r0:ℝ))).mpr h) hq bound
    unfold s0 at hh
    linarith only [hh,le_max_left (φ*e) (regionPrice (Column.r0:ℝ) e φ)]
  · obtain ⟨hJ,hL⟩ := large h
    have hh := mixed_row (φ := φ) (by norm_num [Column.r0] : 2.49 ≤ (Column.r0:ℝ))
      h0 he' h ha hd hJ hL bound
    have hs : Score.scale (Column.r0:ℝ) e ≤ 1 := by
      rw [threshold,div_le_iff₀ (by norm_num [Column.r0])] at h
      rw [Score.scale,div_le_iff₀ (by linarith)]
      linarith only [h]
    rw [show s0*e+Z-(φ-1/2)*e = Z by unfold s0; ring] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hs hz,
      le_max_right (φ*e) (regionPrice (Column.r0:ℝ) e φ)]

theorem mixedRate_nn : 0 ≤ (Column.r0:ℝ) := by norm_num [Column.r0]

theorem half_scale {e : ℝ} (h : 0 ≤ e) (he : e ≤ (Column.y:ℝ)+0.0735) :
    1 ≤ Score.scale ((2-1/0.9661)*Column.rH) e := by
  apply (scale_at h (by norm_num [Column.rH])).mpr
  exact he.trans (by norm_num [threshold,Column.rH,Column.y])

theorem half_rate :
    ((Column.cStar:ℝ)*(3/4*(cr .mixed/0.9661)*Column.r0)+
     (Column.cQ:ℝ)*(3/4*cr .first*((2-1/0.9661)*Column.rH)))/2 ≤ (Column.extCost:ℝ) := by
  norm_num [cr,Column.cQ,Column.rH,Column.r0,Column.extCost,Column.cStar,
    Column.mu,Column.rho,Column.gamma,Column.J,Column.p,Column.t,Column.C]

end Reservations.Exterior.Controls.Region
