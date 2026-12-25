import Reservations.WallMiddleScalar
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The two possible rates in the last regional deduction of §8. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Middle
set_option maxHeartbeats 1600000

def shortRate (z ξ : ℝ) :=
  if z + ξ ≤ 0.062 then (0.086:ℝ)/0.306 else 0.107/0.345

def lower (z ξ : ℝ) :=
  2*ξ + 0.6768 * min (2*0.107-1.85*z)
    (2*0.107-min 0.107 (1.85*z)-(0.1415+z+ξ/2)*shortRate z ξ)

private theorem endpoints :
    0.009 < P 0 + 0.08 ∧ 0.0104 < P 0.115 ∧
    0.01125 < P 0.115 + 0.6768*(2*0.107-1.85*0.115) ∧
    0.01154 < P (0.107/1.85) + 0.6768*(0.107-(0.1415+0.107/1.85)*(0.086/0.306)) ∧
    0.00915 < P 0.062 + 0.6768*(0.107-(0.1415+0.062)*(0.107/0.345)) := by
  norm_num [P,plus,D,K,J,U,V]

theorem lower_bound {z ξ : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.115) (hξ : 0 ≤ ξ) :
    0.009 ≤ P z + lower z ξ := by
  obtain ⟨_,_,left,small,large⟩ := endpoints
  unfold lower
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.6768),add_min,add_min]
  refine le_min ?_ ?_
  · have a := slope_hi hz (by linarith only [hu]) (by norm_num) (by norm_num) hu
    linarith only [left,a,hu,hξ]
  unfold shortRate
  split_ifs with test
  · rcases le_total z (0.107/1.85) with lt|gt
    · rw [min_eq_right (by linarith only [lt])]
      have a := slope_hi hz (by linarith only [hu]) (by norm_num) (by norm_num) lt
      linarith only [small,a,lt,hξ]
    rw [min_eq_left (by linarith only [gt])]
    have a := slope_lo (by norm_num) (by norm_num) hz (by linarith only [hu]) gt
    linarith only [small,a,gt,hξ]
  have cap := min_le_left (0.107:ℝ) (1.85*z)
  rcases le_total z 0.062 with lt|gt
  · have a := slope_hi hz (by linarith only [hu]) (by norm_num) (by norm_num) lt
    linarith only [large,a,lt,hξ,lt_of_not_ge test,cap]
  have a := slope_lo (by norm_num) (by norm_num) hz (by linarith only [hu]) gt
  linarith only [large,a,gt,hξ,cap]

def lowerCredit (e z : ℝ) :=
  if 0.115 ≤ z then 0 else min 0.08 (max 0 (lower z (max 0 (e-0.283))))

theorem lower_credit {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.17) (e : ℝ) :
    0.009 ≤ P z + lowerCredit e z := by
  obtain ⟨zero,big,_⟩ := endpoints
  unfold lowerCredit
  split_ifs with test
  · have a := slope_lo (by norm_num) (by norm_num) hz hu test
    linarith only [a,big,test]
  rw [add_min]
  refine le_min ?_ ?_
  · have a := slope_lo le_rfl (by norm_num) hz hu hz
    linarith only [a,zero,hz]
  exact (lower_bound hz (le_of_not_ge test) (le_max_left _ _)).trans
    (add_le_add le_rfl (le_max_right _ _))

end Reservations.Laminar.HeadTripod.Middle
#print axioms Reservations.Laminar.HeadTripod.Middle.lower_credit
