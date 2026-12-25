import Reservations.CloudRatioPrice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Converting the exact trace cost into a layer budget -/
namespace Reservations.Bands.Region.Schedule.DensityTest

set_option maxHeartbeats 900000
theorem scaled_cost {a k p d z L y U V : ℤ} (h : Profile a k p d z L y U V)
    {e v f t : ℝ}
    (he : (U:ℝ) = 2*a+4*((k:ℝ)-1)+2*z-e)
    (hv : (V:ℝ) = 2*a+4*((k:ℝ)-1)-v)
    (hf : 0.16613 ≤ f) (ht : (1+t)*f ≤ 0.20812) :
    (budget a k d L U V:ℝ)/1000000 + 0.03796*(L:ℝ) +
      0.00955*((a:ℝ)+2*k) + 0.0573*v + (1+t)*f*e + 0.116013*(d:ℝ) ≤
    2*f*z - (0.093*(L:ℝ) - (if L=1 then 0.01513 else 0)) +
      t*f*(e-(2*(a:ℝ)+4*((k:ℝ)-1))) + 1.160*(a:ℝ) + 1.320752*((k:ℝ)-1) := by
  have b : 0 ≤ 2*(a:ℝ)+4*((k:ℝ)-1) := by
    exact_mod_cast (show 0 ≤ 2*a+4*(k-1) by have := h.ha; have := h.hk; omega)
  have pos : (0:ℝ) ≤ U := by exact_mod_cast h.hy.trans h.paid
  have large := mul_le_mul_of_nonneg_right hf pos
  rw [he] at large
  unfold budget
  split <;> push_cast <;>
    linarith only [he,hv,large,mul_le_mul_of_nonneg_right ht b]

end Reservations.Bands.Region.Schedule.DensityTest
#print axioms Reservations.Bands.Region.Schedule.DensityTest.scaled_cost
