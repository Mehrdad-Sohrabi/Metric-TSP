import CloudCoverFairAllocation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Keep a small deterministic rounding reserve from each of the
rational layout certificates, for both positive and negative slots. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap
open scoped Classical
set_option maxHeartbeats 1600000

def buffer : ℝ := 1 / 1000000000
namespace Rates
variable (a : Rates)

structure Safe : Prop where
  mark : weightFactor+buffer ≤ (a.mark : ℝ) + T*(7/12-(a.c:ℝ)/3) + V*(7/12-(a.b:ℝ)/12)
  high : ∀ i, weightFactor+buffer ≤ (a.high i : ℝ) +
    T*(1/2+(2*(a.c:ℝ)+(a.g:ℝ))/12)+V*(1/2+((a.z:ℝ)+(a.b:ℝ)-(a.d:ℝ))/24)
  low : ∀ i, (a.low i : ℝ) + T*(7/12) + V*(7/12) ≤ weightFactor-buffer
  room : (a.transfer:ℝ)+3/10 < (a.room:ℝ)

theorem safe_high {u v w : Rat} (h : Signed.target+Signed.margin ≤ Signed.mix u v w) :
    weightFactor+buffer ≤ (u:ℝ)+T*(v:ℝ)+V*(w:ℝ) := by
  have ht : ((Signed.target+Signed.margin:Rat):ℝ) ≤ ((Signed.mix u v w):ℝ) := by exact_mod_cast h
  norm_num [Signed.mix,Signed.target,Signed.margin,Signed.T,Signed.V] at ht
  unfold buffer weightFactor Cover.pHat T V
  linarith

theorem safe_low {u v w : Rat} (h : Signed.mix u v w ≤ Signed.target-Signed.margin) :
    (u:ℝ)+T*(v:ℝ)+V*(w:ℝ) ≤ weightFactor-buffer := by
  have ht : ((Signed.mix u v w):ℝ) ≤ ((Signed.target-Signed.margin:Rat):ℝ) := by exact_mod_cast h
  norm_num [Signed.mix,Signed.target,Signed.margin,Signed.T,Signed.V] at ht
  unfold buffer weightFactor Cover.pHat T V
  linarith

theorem safe_bounds (h : Signed.PriceBounds a.certificate) : a.Safe := by
  obtain ⟨hm,h₀,h₁,k₀,k₁,hr⟩ := h
  simp only [certificate] at hm h₀ h₁ k₀ k₁ hr
  constructor
  · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using safe_high hm
  · intro i
    cases i
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using safe_high h₀
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using safe_high h₁
  · intro i
    cases i
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using safe_low k₀
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_one] using safe_low k₁
  · have he : (3:ℝ)/10 < ((a.room - a.transfer : Rat):ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hr
    rw [Rat.cast_sub] at he
    linarith

theorem safe (L : Signed.Layout) : (ofLayout L).Safe := safe_bounds _ (valid L)

end Rates
end Reservations.Selection.System
#print axioms Reservations.Selection.System.Rates.safe
