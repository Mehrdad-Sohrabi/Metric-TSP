import Reservations.SiteHighSettlement
import Reservations.LogBounds
import Reservations.SpokeAverage
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The upper-rate discount in the site comparison
The spoke comparison on the excess boundary has a one-sided
secant estimate. Extending off the boundary costs at most lam
per unit of excess lost. All the constants here are rational.
-/
namespace Reservations.Sites
set_option maxHeartbeats 2800000
set_option maxRecDepth 6400

def spokeLine (z E : ℚ) := lam * (α z * (1+z+E-0.283) - 1.101) - lambdaS*(z+0.07220)
def boundarySlope := 1+2*((1+u)/ds-2)

theorem line_rate {z : ℚ} (hz : 0.61 ≤ z) :
    0.89 ≤ α z ∧ α z ≤ 1 ∧ 1-5*max 0 (zc-z) ≤ α z := by
  unfold α
  split
  · next h =>
    have hu : 0 < 1-z := by linarith [highSlopes.2.1]
    have hq : q*zc = 1-zc := by decide +kernel
    have hq1 : 0 < q := by decide +kernel
    have hb : 0.89*(1-0.61) ≤ q*0.61 := by decide +kernel
    have hq2 : q+1 ≤ 5*(1-zc) := by decide +kernel
    rw [max_eq_right (sub_nonneg.mpr h.le)]
    refine ⟨(le_div_iff₀ hu).mpr ?_,(div_le_iff₀ hu).mpr ?_,(le_div_iff₀ hu).mpr ?_⟩
    · linarith only [hb,hz,mul_le_mul_of_nonneg_left hz hq1.le]
    · linarith only [hq,h,mul_le_mul_of_nonneg_left h.le hq1.le]
    · have hs : q+1 ≤ 5*(1-z) := by linarith
      linarith only [hq,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)]
  · exact ⟨by norm_num,le_rfl,by linarith [le_max_left 0 (zc-z)]⟩

theorem upper_at_boundary {z : ℚ} (hz : 0.61 ≤ z) :
    tent z ≤ spokeLine z (E₀ z) := by
  let F := 1+zc+E₀ zc-0.283
  have k : 0 < lam := by decide +kernel
  have b : 0 < boundarySlope := by decide +kernel
  have m : lam*(5*F + boundarySlope) ≤ 40 := by unfold F; decide +kernel
  have inc : lambdaS ≤ lam*boundarySlope := by decide +kernel
  have exactF : 1+z+E₀ z-0.283 = F + boundarySlope*(z-zc) := by
    unfold F E₀ w boundarySlope
    have hds : ds ≠ 0 := by decide +kernel
    field_simp
    ring
  have atc : 0.93 < lam*(F-1.101) - lambdaS*(zc+0.07220) := by
    unfold F; decide +kernel
  have hp : 0 < lambdaS := by decide +kernel
  unfold spokeLine tent posPart
  rw [exactF]
  rcases lt_or_ge z zc with h|h
  · rw [max_eq_right (sub_nonneg.mpr h.le), max_eq_left (sub_nonpos.mpr h.le)]
    have rate := (line_rate hz).2.2
    rw [max_eq_right (sub_nonneg.mpr h.le)] at rate
    have le := mul_le_mul_of_nonneg_right rate (show 0 ≤ F by unfold F;decide +kernel)
    have l := mul_le_mul_of_nonpos_right (line_rate hz).2.1
      (mul_nonpos_of_nonneg_of_nonpos b.le (sub_nonpos.mpr h.le))
    linarith only [atc, mul_le_mul_of_nonneg_left le k.le, mul_le_mul_of_nonneg_left l k.le,
      mul_le_mul_of_nonneg_right m (sub_nonneg.mpr h.le),
      mul_nonneg hp.le (sub_nonneg.mpr h.le)]
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h),α,ite_eq_right (not_lt.mpr h)]
    linarith only [atc,h,mul_le_mul_of_nonneg_right inc (sub_nonneg.mpr h)]

theorem upper_discount {z E : ℚ} (hz : 0.61 ≤ z) :
    improvement false z E ≤ spokeLine z E := by
  have hi := upper_at_boundary hz
  have h₀ : 0 ≤ α z := (by norm_num : (0:ℚ) ≤ 0.89).trans (line_rate hz).1
  have h₁ : α z ≤ 1 := (line_rate hz).2.1
  have k : 0 < lam := by decide +kernel
  have he := (mul_le_mul_of_nonneg_left (le_max_right 0 (E₀ z-E)) h₀).trans
    (mul_le_mul_of_nonneg_right h₁ (le_max_left 0 (E₀ z-E)))
  unfold spokeLine at hi ⊢
  change tent z - lam*max 0 (E₀ z-E) ≤ _
  linarith only [hi,mul_le_mul_of_nonneg_left he k.le]

#print axioms upper_discount
end Reservations.Sites
