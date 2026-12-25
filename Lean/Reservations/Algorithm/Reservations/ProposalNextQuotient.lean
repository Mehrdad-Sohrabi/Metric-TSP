import Reservations.ProposalNextActual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Preserving the high bonus when normalizing by the actual attachment mean -/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300

def fraction (e p : ℝ) := min 1 (2.6*(1-e/2)/p)

variable {m e p t z : ℝ}

theorem fraction_nn (he : e ≤ 2) (hp : 0 < p) : 0 ≤ fraction e p :=
  le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num) (by linarith)) hp.le)

theorem fraction_trade (he₀ : 0.4 ≤ e) (he : e ≤ 2)
    (hp : 2+e/2 ≤ p) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (ht' : t ≤ gap m*(2+e/2)) (htz : 0 < t → t + gap m*(p-(2+e/2)) ≤ z) :
    min 1 (2.6*(2-e)/(4+e)) * t ≤ fraction e p * z := by
  have h₀ : 0 < p := by linarith only [hp,he₀]
  rcases ht.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact mul_nonneg (fraction_nn he h₀) hz
  have h₁ : 0 < 2+e/2 := by linarith only [he₀]
  have hratio : t*p ≤ (2+e/2)*z := by
    linarith only [mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left (htz h) h₁.le]
  have hu : t ≤ z := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hp ht).trans (by rw [mul_comm p];exact hratio)) h₁
  rw [fraction,min_mul_of_nonneg _ _ ht,min_mul_of_nonneg _ _ hz,one_mul,one_mul]
  refine min_le_min hu ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by linarith only [he₀]) h₀]
  linarith only [mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr he)]

theorem regional_fraction (_hm : m ≤ 0.7115) (he₀ : 0.4 ≤ e) (he : e ≤ 2)
    (hp : 2+e/2 ≤ p) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (ht' : t ≤ gap m*(2+e/2)) (htz : 0 < t → t + gap m*(p-(2+e/2)) ≤ z) :
    headCoeff*(weight m e*t) ≤ (cQ:ℝ)*fraction e p*(2.35*z) := by
  have h := fraction_trade he₀ he hp hz ht ht' htz
  have h₀ : weight m e ≤ 9*min 1 (2.6*(2-e)/(4+e)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num),mul_one,← mul_div_assoc,← mul_assoc]
    rw [show (9:ℝ)*2.6 = 23.4 by norm_num]
    exact min_le_right _ _
  have h₁ : weight m e*t ≤ 9*(fraction e p*z) :=
    (mul_le_mul_of_nonneg_right h₀ ht).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num))
  have h₂ : 9*headCoeff ≤ 2.35*(cQ:ℝ) := by
    unfold headCoeff
    have h := Grid.sc_le (by decide +kernel : (9:ℚ)*(mu*gamma) ≤ (235/100)*cQ)
    push_cast at h
    linarith only [h]
  have hn := mul_nonneg (fraction_nn he (show 0 < p by linarith only [hp,he₀])) hz
  linarith only [mul_le_mul_of_nonneg_left h₁ head_nn,mul_le_mul_of_nonneg_right h₂ hn]

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.regional_fraction
