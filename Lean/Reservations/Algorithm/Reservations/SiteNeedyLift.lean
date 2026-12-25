import Reservations.SiteNeedyCosts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Raising the activation target to 1−f_H on the mixed row of §12
-/
namespace Reservations.Sites.Low
set_option maxHeartbeats 1450000

theorem raised_target {z j : ℚ} (hf : f ≤ z) (hk : z ≤ κ) (h0 : 0 ≤ j) (hj : j < 0.105) :
    bonus (coeff j) j (1-z-θ+η₀) + 213/10000 ≤ bonus (coeff j) j (1-fH) := by
  have hα : 0.75 ≤ coeff j := by
    obtain ⟨r,hr,_,hl,_,ht⟩ := lookupHit headRows 0 j complete h0
      (hj.trans (by decide +kernel))
    rw [coeff,ht]
    exact (primaryTableBounds r hr).2 (hl.trans_lt hj)
  have h₁ : 0 ≤ 1-z-θ+η₀-(3+φ)*j := by
    have hb : (3+φ)*0.105 ≤ 1-κ-θ+η₀ := by decide +kernel
    linarith only [hb,hk,mul_le_mul_of_nonneg_left hj.le (by decide +kernel : 0 ≤ 3+φ)]
  have h₂ : rstar ≤ 1-fH-(1-z-θ+η₀) := by rw [rstar]; linarith only [hf]
  have h₃ : 0 ≤ 1-fH-(3+φ)*j := by
    linarith only [h₁,h₂,show 0 ≤ rstar by decide +kernel]
  have h₄ := mul_le_mul hα h₂ (by decide +kernel) ((by decide +kernel : (0:ℚ) ≤ 0.75).trans hα)
  rw [bonus,bonus,posPart,posPart,max_eq_right h₁,max_eq_right h₃]
  linarith only [mul_le_mul_of_nonneg_left h₄ (by decide +kernel : 0 ≤ γ),
    show 213/10000 ≤ γ*(0.75*rstar)/2 by decide +kernel]
end Reservations.Sites.Low
