import Reservations.RegionalBridge

/-!
# The scalar inequality for all parent excesses

On the third row the reciprocal of the price multiplier is affine.
Multiplying the inequality by that reciprocal before interpolation
preserves linearity in the nonmixed penalty coefficient.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

def profile (mix : Bool) (z e : ℝ) :=
  Score.score (1-z) ρ (α z) (lower mix z e) (fallback mix z e) δ (limit mix z e)

def potential (mix : Bool) (z e x : ℝ) (j : ℕ) :=
  if z ≤ 0.934 then Score.estimate (profile mix z e) (1-z+x) j
  else 3/4*Score.highBound (1-z) (1-z+x) x Λ (lower mix z e) (strongFallback mix z e)
    δ (limit mix z e)

theorem as_potential (m : Mode) (z x : ℝ) (j : ℕ) :
    bound m j z x = cr m*z*potential (mixed m) z (β m) x j := by
  unfold bound points potential profile
  rw [val_U,val_V,val_bar,val_Vplus]

theorem limit_affine (mix : Bool) (z t e₁ e₂ : ℝ) :
    limit mix z (blend t e₁ e₂) = blend t (limit mix z e₁) (limit mix z e₂) := by
  unfold blend limit Score.psi
  ring

theorem lower_affine (mix : Bool) (z t e₁ e₂ : ℝ) :
    lower mix z (blend t e₁ e₂) = blend t (lower mix z e₁) (lower mix z e₂) := by
  unfold blend lower upper Score.psi
  ring

theorem fallback_affine (mix : Bool) (z t e₁ e₂ : ℝ) :
    fallback mix z (blend t e₁ e₂) = blend t (fallback mix z e₁) (fallback mix z e₂) := by
  unfold fallback ordinaryFallback limit blend upper Score.psi
  split_ifs <;> ring

theorem strong_affine (mix : Bool) (z t e₁ e₂ : ℝ) :
    strongFallback mix z (blend t e₁ e₂) =
      blend t (strongFallback mix z e₁) (strongFallback mix z e₂) := by
  unfold strongFallback upper Score.psi blend
  ring

theorem profile_affine (mix : Bool) (z t e₁ e₂ : ℝ) (j : ℕ) :
    profile mix z (blend t e₁ e₂) j =
      blend t (profile mix z e₁ j) (profile mix z e₂ j) := by
  unfold profile
  rw [limit_affine,lower_affine,fallback_affine]
  unfold Score.score Score.z7 blend
  split <;> ring

theorem potential_affine (mix : Bool) (z t e₁ e₂ x : ℝ) (j : ℕ) :
    potential mix z (blend t e₁ e₂) x j =
      blend t (potential mix z e₁ x j) (potential mix z e₂ x j) := by
  unfold potential
  split
  · unfold Score.estimate Score.slope
    simp only [profile_affine]
    unfold blend
    ring
  · rw [limit_affine,lower_affine,strong_affine]
    unfold Score.highBound blend
    ring

theorem mixed_scalar {z x : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ maxX .mixed) {two : Bool} (h : applies .mixed two z)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8) :
    demand .mixed two z x ≤ cr .mixed*z*potential true z 0.516 x j :=
  (scalar hz hz' hx hx' h hj hj').trans_eq (as_potential .mixed z x j)

theorem first_scalar {z x : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 2/3)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8) :
    τ z+extra z-(φ-1/2)*x ≤ cr .first*z*potential false z 0.53 x j := by
  have h := (scalar (m:=.first) (two:=false) hz hz' hx hx'
    (by simp [applies]) hj hj').trans_eq (as_potential .first z x j)
  simpa [demand,factor,price,Ω,capPrice,chargeL,chargeJ,mixed,β] using h

def thirdPrice (z x : ℝ) := τ z+extra z-(z-τ z)/2-(φ-1/2)*x
def thirdFactor (e : ℝ) := (cr .high/cr .low)*(2-e)+e-1
def thirdRate (e : ℝ) := cr .high/thirdFactor e
def thirdBeta (e : ℝ) := 0.53+0.16*(e-1)

theorem third_pos {e : ℝ} (_he : 1 ≤ e) (he' : e ≤ 2) : 0 < thirdFactor e := by
  have hh : 1 ≤ cr .high/cr .low := by norm_num [cr]
  unfold thirdFactor
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr he')]

theorem third_scalar {e z x : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 7/6)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8) :
    thirdPrice z x ≤ thirdRate e*z*potential false z (thirdBeta e) x j := by
  have l : thirdPrice z x ≤ cr .low*z*potential false z 0.53 x j := by
    have h := (scalar (m:=.low) (two:=false) hz hz' hx hx'
      (by simp [applies]) hj hj').trans_eq (as_potential .low z x j)
    simpa [demand,factor,price,Ω,capPrice,chargeL,chargeJ,mixed,β,thirdPrice] using h
  have r : thirdPrice z x ≤ cr .high*z*potential false z 0.69 x j := by
    have h := (scalar (m:=.high) (two:=false) hz hz' hx hx'
      (by simp [applies]) hj hj').trans_eq (as_potential .high z x j)
    simpa [demand,factor,price,Ω,capPrice,chargeL,chargeJ,mixed,β,thirdPrice] using h
  have k : 0 ≤ cr .high/cr .low := by norm_num [cr]
  have eq : cr .high/cr .low*cr .low = cr .high :=
    div_mul_cancel₀ _ (show cr .low ≠ 0 by norm_num [cr])
  have h₁ := mul_le_mul_of_nonneg_left l (mul_nonneg k (sub_nonneg.mpr he'))
  have h₂ := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr he)
  have heq := congrArg (fun y => y*(2-e)*z*potential false z 0.53 x j) eq
  rw [thirdRate,show thirdBeta e = blend (e-1) 0.53 0.69 by unfold thirdBeta blend; ring,
    potential_affine,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (third_pos he he')]
  unfold blend thirdFactor
  linarith only [h₁,h₂,heq]

end Reservations.Exterior.Controls.Region
