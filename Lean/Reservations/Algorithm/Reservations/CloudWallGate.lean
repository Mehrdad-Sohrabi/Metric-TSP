import Reservations.CloudWallFirst
import Reservations.CloudWallSecond
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, exact scalar comparison for the full middle interval. Both bounds use the same mixed proposal probability. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

def weight (e t z Δ : ℝ) :=
  (1-e/2)*base t z*(box e z*(V e-z)+z*floorLink e t) +
    (1-e)*box e z*floorLink e t*Δ

variable {e a j u l t z Δ : ℝ} {v w : Pole} (D : Data e a j u l t z v w)
    (B : CaseY e a j u v w)

include D

theorem Data.floor_upper : floorLink e t ≤ 0.218 := by
  unfold floorLink
  exact max_le (by norm_num) (by linarith only [D.low,D.z0,D.zt])

theorem Data.prob_weight (hd : 0 ≤ Δ) :
    weight e t z Δ ≤ prob e a * (base t z * (box e z*(V e-z+a/2) + z*floorLink e t)
      + box e z * floorLink e t * Δ) := by
  have hB : floorLink e t ≤ box e z := by
    refine le_trans D.floor_upper ?_
    unfold box
    linarith only [D.cap,D.zt,D.upper]
  have hV : V e ≤ prob e a := by
    unfold V
    linarith only [D.low,D.prob_min]
  have h₁ : box e z*(V e-z)+z*floorLink e t ≤ prob e a * box e z := by
    linarith only [mul_le_mul_of_nonneg_left hB D.z0,mul_le_mul_of_nonneg_right hV D.box_pos]
  unfold weight
  rw [mul_add (prob e a)]
  refine add_le_add ?_ ?_
  · have h₂ := mul_le_mul_of_nonneg_left h₁ D.a0
    unfold prob at h₂ ⊢
    linarith only [mul_le_mul_of_nonneg_left h₂ D.base_pos]
  have h₃ := mul_le_mul_of_nonneg_right D.prob_min
    (mul_nonneg (mul_nonneg D.box_pos (show 0 ≤ floorLink e t from le_max_left _ _)) hd)
  linarith only [h₃]

theorem Data.weight_range (hd : 0 ≤ Δ) (hd' : Δ ≤ 0.0335) :
    0 ≤ weight e t z Δ ∧ 3.41040 * weight e t z Δ ≤ 1 := by
  have he : 0 ≤ 1-e := by linarith only [D.cap]
  have he' : 0 ≤ 1-e/2 := by linarith only [D.cap]
  have hb := D.base_pos
  have hB := D.box_pos
  have hV := D.V_pos
  have hz := D.z0
  have hT : 0 ≤ floorLink e t := le_max_left _ _
  unfold weight
  refine ⟨by positivity,?_⟩
  have e₁ : 1-e/2 ≤ 1 := by linarith only [D.low]
  have e₂ : 1-e ≤ 1 := by linarith only [D.low]
  have v₁ : V e-z ≤ 0.577 := by unfold V; linarith only [D.low,hz]
  have b₁ : box e z ≤ 1 := by unfold box; linarith only [D.low,hz]
  have s₁ : base t z ≤ 0.303 := by unfold base; linarith only [D.zt]
  have z₁ : z ≤ 0.287 := D.zt.trans D.upper
  have f₁ := D.floor_upper
  refine le_trans (b:=3.41040 * (1*0.303*(1*0.577+0.287*0.218)+1*1*0.218*0.0335)) ?_
    (by norm_num)
  gcongr

include B in
theorem second_restore (hd : 0 ≤ Δ) (hd' : Δ ≤ 0.0335)
    (hh : 2*base t z + Δ ≤ v.p.single + w.p.single) :
    3.41040 * weight e t z Δ * (u-e/2) ≤ (Column.K:ℝ) * fullTerm e a v w + l := by
  obtain ⟨hw,hc⟩ := D.weight_range hd hd'
  have C : 0 ≤ 3.41040 * weight e t z Δ := by positivity
  have h₁ : weight e t z Δ * max 0 (u-e/2-l) ≤ fullTerm e a v w := by
    refine le_trans (mul_le_mul_of_nonneg_right (D.prob_weight hd) (le_max_left _ _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (second_both D B hh)
      (by linarith only [D.cap,D.prob_min])
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 3.41040 by norm_num)).trans D.price_scale
  have h₃ := mul_le_mul_of_nonneg_left (le_max_right 0 (u-e/2-l)) C
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hc D.l0]

theorem Data.box_lower {r : ℝ} (hr : z ≤ r) (hr' : 0 < r) (hB : r ≤ 1-e/2-0.008) :
    0.990*(1-e/2)*(1-z/r) ≤ box e z := by
  have h₁ : 0 ≤ 1-z/r := sub_nonneg.mpr ((div_le_one hr').mpr hr)
  have h₂ : 0.990*(1-e/2) ≤ 1-e/2-0.008 := by linarith only [D.cap]
  refine le_trans (mul_le_mul_of_nonneg_right h₂ h₁) ?_
  have h₃ : z ≤ (1-e/2-0.008)*(z/r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (div_nonneg D.z0 hr'.le))
    rw [mul_div_cancel₀ _ hr'.ne']
  unfold box
  linarith only [h₃]

theorem Data.normalPrice : priceY e t z - t ≤ 3.41040 * weight e t z 0 * (u-e/2) := by
  have h₁ := D.box_lower (r:=0.79) (by linarith only [D.zt,D.upper]) (by norm_num)
    (by linarith only [D.cap])
  have h₂ : 0 ≤ z*floorLink e t := mul_nonneg D.z0 (le_max_left _ _)
  have h₃ := mul_le_mul_of_nonneg_right h₁ D.V_pos
  have h₄ := le_trans h₃ (le_add_of_nonneg_right h₂)
  have C := mul_nonneg (mul_nonneg (show 0 ≤ 1-e/2 by linarith only [D.cap]) D.base_pos)
    (show 0 ≤ u-e/2 by linarith only [D.share_min,D.cap])
  have p := mul_le_mul_of_nonneg_left h₄ C
  unfold priceY K U weight base
  unfold base at p
  rw [D.share] at p ⊢
  linarith only [p]

theorem Data.bonusPrice (ht : t ≤ 0.17) (he : e ≤ 0.312) :
    plus e t z - t ≤ 3.41040 * weight e t z 0.0335 * (u-e/2) := by
  have h₁ := D.box_lower (r:=0.836) (by linarith only [D.zt,D.upper]) (by norm_num)
    (by linarith only [he])
  have h₀ : 0 ≤ 0.5-t-e := by linarith only [ht,he]
  have h₂ := mul_le_mul_of_nonneg_right
    (show 0.990*(1-e/2) ≤ 1 by linarith only [D.low]) (mul_nonneg D.z0 h₀)
  have h₃ := mul_le_mul_of_nonneg_right h₁ D.V_pos
  have h₄ := add_le_add h₃ h₂
  have C := mul_nonneg (mul_nonneg (show 0 ≤ 1-e/2 by linarith only [D.cap]) D.base_pos)
    (show 0 ≤ u-e/2 by linarith only [D.share_min,D.cap])
  have C' := mul_nonneg (mul_nonneg (show 0 ≤ 1-e by linarith only [D.cap]) h₀)
    (show 0 ≤ u-e/2 by linarith only [D.share_min,D.cap])
  have p := mul_le_mul_of_nonneg_left h₄ C
  have q := mul_le_mul_of_nonneg_left h₁ C'
  unfold plus K J U weight base floorLink
  unfold base at p
  rw [max_eq_right h₀,D.share]
  rw [D.share] at p q
  linarith only [p,q]

include B in
theorem second : scoreY e t z - t ≤ (Column.K:ℝ) * fullTerm e a v w + l := by
  unfold scoreY
  split_ifs with hq
  · exact D.normalPrice.trans (second_restore D B (by norm_num) (by norm_num)
      (by linarith only [Y_single D B,Y_single D.swap B.swap]))
  push Not at hq
  exact (D.bonusPrice hq.1.le hq.2.le).trans (second_restore D B (by norm_num)
    (by norm_num) (Y_pair_gain D B hq.2.le))

/-- Middle witness price including its independent regional and ancestor corrections. -/
theorem saving_bound (cases : CaseI e a u l v w ∨ CaseY e a j u v w) :
    saving e t z - t ≤ (Column.K:ℝ) * fullTerm e a v w + l + regional e t z := by
  rcases cases with h|h
  · linarith only [first D h,(capped e t z).1,
      show saving e t z ≤ priceI e t from min_le_left _ _]
  have h' := second D h
  linarith only [h',show saving e t z ≤ scoreY e t z + regional e t z from min_le_right _ _]

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.second
#print axioms Reservations.Exterior.Proposals.Small.Mid.saving_bound
