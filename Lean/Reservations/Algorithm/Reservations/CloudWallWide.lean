import Reservations.CloudWallFirst
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Use the full available width in the first witness comparison. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

def firstPrice (e t z : ℝ) :=
  t + K e * (U e-t) * (1-1.5*(t-z)) * (1-2*(t-z))

variable {e a j u l t z m M : ℝ} {v w : Pole} (D : Data e a j u l t z v w)
  (B : CaseI e a u l v w) (em : m = u-total v w-(e+a)/4)
  (eM : M = 0.5-t+total v w-(e-a)/4)

include D B em eM in
private theorem first_tight : firstPrice e t z - t ≤ (Column.K:ℝ) * fullTerm e a v w + l := by
  have ht : 0 ≤ U e-t := by unfold U; linarith only [D.cap,D.upper]
  have h₁ : 0.303*(1-1.5*(t-z)) ≤ h u := by
    refine le_trans ?_ (chord D.share_min D.share_max)
    rw [D.share]
    exact le_of_eq (by ring)
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (sq_nonneg (1-e/2)) ht)).trans (first_law D em eM)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*u by linarith only [D.share_min])
  refine le_trans ?_ (first_restore D B em eM)
  rw [D.share] at h₃ ⊢
  unfold firstPrice K
  linarith only [h₃]

include D B in
theorem first_wide : firstPrice e t z - t ≤ (Column.K:ℝ) * fullTerm e a v w + l :=
  first_tight D B rfl rfl

private theorem first_left {s : ℝ} (he : 0.282 ≤ e) (hi : e ≤ 0.312)
    (hs : 0 ≤ s) (hu : s ≤ 0.287) :
    Laminar.HeadTripod.Middle.D e + 0.004 ≤ priceI e s := by
  rcases le_total s 0.1135 with h|h
  · linarith only [caseI_left he (by linarith only [hi]) hs h]
  rcases le_total s 0.227 with h'|h'
  · linarith only [caseI_right he (by linarith only [hi]) h h']
  have k : 0.725 ≤ K e := by
    unfold K
    linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 0.844 by norm_num)
      (show 0.844 ≤ 1-e/2 by linarith only [hi]) 2]
  have v : 0.057 ≤ U e - s := by unfold U; linarith only [hi,hu]
  have p : 0.725*0.057*0.56*0.426 ≤ K e * (U e-s) * (1-1.5*s) * (1-2*s) := by
    have hk : 0 ≤ K e := by linarith only [k]
    have hv : 0 ≤ U e-s := by linarith only [v]
    have hw : 0 ≤ 1-1.5*s := by linarith only [hu]
    gcongr <;> linarith only [k,v,hu]
  unfold Laminar.HeadTripod.Middle.D priceI
  linarith only [he,h',p]

private theorem first_end {s : ℝ} (he : 0.282 ≤ e) (hi : e ≤ 0.312)
    (hs : 0 ≤ s) (hu : s ≤ 0.287) :
    Laminar.HeadTripod.Middle.D e + 0.004 + 0.36*(0.287-s) ≤ firstPrice e 0.287 (0.287-s) := by
  have k : 0.725 ≤ K e := by
    unfold K
    linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 0.844 by norm_num)
      (show 0.844 ≤ 1-e/2 by linarith only [hi]) 2]
  have v : 0 ≤ U e - 0.287 := by unfold U; linarith only [hi]
  have p : 0.725 * (U e-0.287) * (1-1.5*s) * (1-2*s) ≤
      K e * (U e-0.287) * (1-1.5*s) * (1-2*s) := by gcongr <;> linarith only [hu]
  have b : 0 ≤ (e-0.282)*s := mul_nonneg (sub_nonneg.mpr he) hs
  unfold Laminar.HeadTripod.Middle.D firstPrice
  rw [sub_sub_cancel]
  unfold U at p v ⊢
  linarith only [p,b,hs,he,mul_nonneg v (sq_nonneg s)]

theorem first_lower (he : 0.282 ≤ e) (hi : e ≤ 0.312) (hz : 0 ≤ z)
    (ht : z ≤ t) (hu : t ≤ 0.287) :
    Laminar.HeadTripod.Middle.D e + 0.004 + 0.36*z ≤ firstPrice e t z := by
  let s := t-z
  let a := K e*(1-1.5*s)*(1-2*s)
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hu' : s ≤ 0.287 := by unfold s; linarith only [hu,hz]
  have left := first_left he hi hs hu'
  have right := first_end he hi hs hu'
  rw [firstPrice,sub_sub_cancel] at right
  unfold priceI at left
  unfold firstPrice
  rcases le_total a 0.64 with h|h
  · have inc := mul_nonneg (sub_nonneg.mpr h) hz
    unfold a s at inc
    unfold s at left
    linarith only [left,inc]
  have dec := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
  unfold a s at dec
  unfold s at right
  linarith only [right,dec]

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.first_wide
#print axioms Reservations.Exterior.Proposals.Small.Mid.first_lower
