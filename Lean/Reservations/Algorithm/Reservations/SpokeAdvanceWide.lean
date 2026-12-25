import Reservations.Sites
import Reservations.SiteScalars

/-! # The wide mixed partner interval in §12

The tangent mixed price differs from the plain exterior price by at
most 0.204 on the whole interval. Each branch is affine with positive
slope, so only the right endpoint needs an exact check.
-/
namespace Reservations.Sites
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600

theorem wide_mixed {e : ℚ} (he : e ≤ yPlus) :
    mixed e ≤ 0.204 + cQ*χ*φ*e + γ*e/2 := by
  have hi : χ * (cStar * (φ * yPlus) + cQ * φ * yPlus) / 2 ≤
      0.204 + cQ*χ*φ*yPlus := by decide +kernel
  have hj : χ * (cStar * (curve r₀ y + curveSlope r₀ y * (yPlus-y)) + cQ * φ * yPlus) / 2 ≤
      0.204 + cQ*χ*φ*yPlus := by decide +kernel
  have si : 0 ≤ χ*(cStar*φ-cQ*φ) := by decide +kernel
  have sj : 0 ≤ χ*(cStar*curveSlope r₀ y-cQ*φ) := by decide +kernel
  rw [mixed]
  rcases le_total (φ * e) (curve r₀ y + curveSlope r₀ y * (e-y)) with h|h
  · rw [max_eq_right h]
    linarith only [hj,mul_nonneg sj (sub_nonneg.mpr he)]
  rw [max_eq_left h]
  linarith only [hi,mul_nonneg si (sub_nonneg.mpr he)]

theorem wide_funds {z : ℚ} (hz : f ≤ z) :
    0.204 ≤ chosen z + γ/2*(1-z-q*z) + σ*θ + 35.5*(z-f) := by
  have h : 0.204 ≤ chosen f + γ/2*(1-f-q*f) + σ*θ := by decide +kernel
  have h' : 0 ≤ 35.5 - (σ+γ/2)*(1+q) := by decide +kernel
  unfold chosen at *
  linarith only [h,mul_nonneg h' (sub_nonneg.mpr hz)]

end Reservations.Sites
