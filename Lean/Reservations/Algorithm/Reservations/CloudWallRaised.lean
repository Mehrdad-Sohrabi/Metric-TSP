import Reservations.CloudWallGain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Retain the off-pole exit loss in the expected contribution of a middle proposal. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

variable {e a j u l t z d : ℝ} {v w : Pole} (D : Data e a j u l t z v w)
    (B : CaseY e a j u v w) (hd : 0 ≤ d) (hcap : d ≤ e/2)
    (used : v.σ + w.σ + d ≤ (e+a)/2)

include D hcap
theorem raised_upper : raisedFloor e t d ≤ 0.359 := by
  unfold raisedFloor
  exact max_le (by norm_num) (by linarith only [D.low,D.z0,D.zt,hcap])

theorem raised_prob_weight :
    raisedWeight e t z d ≤ prob e a * (base t z * (box e z*(V e-z+d+a/2) + z*raisedFloor e t d)
      + box e z * raisedFloor e t d * 0.0335) := by
  have hB : raisedFloor e t d ≤ box e z := by
    refine le_trans (raised_upper D hcap) ?_
    unfold box
    linarith only [D.cap,D.zt,D.upper]
  have hV : V e+d ≤ prob e a := by
    unfold V
    linarith only [hcap,D.prob_min]
  have h₁ : box e z*(V e-z+d)+z*raisedFloor e t d ≤ prob e a * box e z := by
    linarith only [mul_le_mul_of_nonneg_left hB D.z0,mul_le_mul_of_nonneg_right hV D.box_pos]
  unfold raisedWeight
  rw [mul_add (prob e a)]
  refine add_le_add ?_ ?_
  · have h₂ := mul_le_mul_of_nonneg_left h₁ D.a0
    unfold prob at h₂ ⊢
    linarith only [mul_le_mul_of_nonneg_left h₂ D.base_pos]
  have h₃ := mul_le_mul_of_nonneg_right D.prob_min
    (mul_nonneg D.box_pos (show 0 ≤ raisedFloor e t d from le_max_left _ _))
  linarith only [h₃]

include hd
theorem raised_range :
    0 ≤ raisedWeight e t z d ∧ 3.41040 * raisedWeight e t z d ≤ 1 := by
  have he : 0 ≤ 1-e := by linarith only [D.cap]
  have he' : 0 ≤ 1-e/2 := by linarith only [D.cap]
  have hb := D.base_pos
  have hB := D.box_pos
  have hV := add_nonneg D.V_pos hd
  have hz := D.z0
  have hT : 0 ≤ raisedFloor e t d := le_max_left _ _
  unfold raisedWeight
  refine ⟨by positivity,?_⟩
  have e₁ : 1-e/2 ≤ 1 := by linarith only [D.low]
  have e₂ : 1-e ≤ 1 := by linarith only [D.low]
  have v₁ : V e-z+d ≤ 0.718 := by unfold V; linarith only [D.low,hz,hcap]
  have b₁ : box e z ≤ 1 := by unfold box; linarith only [D.low,hz]
  have s₁ : base t z ≤ 0.303 := by unfold base; linarith only [D.zt]
  have z₁ : z ≤ 0.287 := D.zt.trans D.upper
  have f₁ := raised_upper D hcap
  refine le_trans (b:=3.41040 * (1*0.303*(1*0.718+0.287*0.359)+1*1*0.359*0.0335)) ?_
    (by norm_num)
  gcongr

include used B in
theorem raised_restore :
    raisedPrice e t z d - t ≤ (Column.K:ℝ) * fullTerm e a v w + l := by
  obtain ⟨hw,hc⟩ := raised_range D hd hcap
  have C : 0 ≤ 3.41040 * raisedWeight e t z d := by positivity
  have h₁ : raisedWeight e t z d * max 0 (u-e/2-l) ≤ fullTerm e a v w := by
    refine le_trans (mul_le_mul_of_nonneg_right (raised_prob_weight D hcap) (le_max_left _ _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (both_raised D B used)
      (by linarith only [D.cap,D.prob_min])
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 3.41040 by norm_num)).trans D.price_scale
  have h₃ := mul_le_mul_of_nonneg_left (le_max_right 0 (u-e/2-l)) C
  unfold raisedPrice
  rw [← D.share]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hc D.l0]

include used in
theorem raised_bound (cases : CaseI e a u l v w ∨ CaseY e a j u v w) :
    min (priceI e t) (raisedPrice e t z d) - t ≤ (Column.K:ℝ) * fullTerm e a v w + l := by
  rcases cases with h|h
  · exact (sub_le_sub (min_le_left _ _) le_rfl).trans (first D h)
  exact (sub_le_sub (min_le_right _ _) le_rfl).trans (raised_restore D h hd hcap used)

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.raised_restore
#print axioms Reservations.Exterior.Proposals.Small.Mid.raised_bound
