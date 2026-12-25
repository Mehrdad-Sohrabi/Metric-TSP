import Reservations.TailFlat

/-!
# The variable-threshold portion of the two price schedules
-/
noncomputable section
namespace Reservations.Exterior.Score
set_option maxHeartbeats 1500000

def ramp (b : ℝ) := if b ≤ 0.20 then 0.30*b else 0.060+0.025*(b-0.20)/0.14

def rampG (mixed : Bool) (b : ℝ) :=
  if mixed ∧ 0.30 < b ∧ b ≤ 0.33 then 0.30*b else 0.29*b

theorem ramp_bounds {b : ℝ} (mixed : Bool) (b0 : 0 ≤ b) (b1 : b ≤ 0.335) :
    0.25*b ≤ ramp b ∧ ramp b ≤ 0.30*b ∧ 0.29*b ≤ rampG mixed b ∧
      rampG mixed b * (1-b/2) ≤ ramp b := by
  have h : 0.060+0.025*(b-0.20)/0.14 = 0.060+5/28*(b-0.20) := by ring
  unfold ramp rampG
  rw [h]
  split
  · split <;> exact ⟨by linarith,le_rfl,by linarith,by nlinarith⟩
  · split
    · rename_i h
      exact ⟨by linarith,by linarith,by linarith,
        by linarith only [sq_nonneg (b-0.33),h.2.2]⟩
    · exact ⟨by linarith,by linarith,le_rfl,
        by linarith only [sq_nonneg (b-0.335),b1]⟩

def rampU (mixed : Bool) (b lam β : ℝ) :=
  (1-lam*b)*(psi b β + rampG mixed b)

theorem price_ramp {b β γ lam ρ π ζ : ℝ} (mixed : Bool) (b0 : 0 < b) (b1 : b ≤ 0.335)
    (be0 : 0 ≤ β) (be1 : β ≤ 0.69) (g0 : 0 ≤ γ) (g1 : γ ≤ 0.015)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (ch : Chances b lam π ζ) :
    Priced b lam ρ β γ (b/2) (ramp b) π ζ (rampU mixed b lam β)
      (psi b β+γ*b) (cActual b lam ρ) := by
  obtain ⟨wl,wh,pg,wg⟩ := ramp_bounds mixed b0.le b1
  have t0 : 0 < b/2 := half_pos b0
  have t1 : b/2 < 1 := by linarith
  have gg := mul_nonneg g0 b0.le
  have gg' := mul_le_mul_of_nonneg_right g1 b0.le
  have p0 : 0.768 ≤ psi b β := by
    unfold psi
    linarith only [mul_le_mul be1 b1 b0.le (by norm_num)]
  have p1 : psi b β ≤ 1 := by
    unfold psi
    linarith only [mul_nonneg be0 b0.le]
  have rl : -(0.60:ℝ) ≤ (γ*b-ramp b)/(b/2) := by
    rw [le_div_iff₀ t0]
    linarith only [wh,gg]
  have rh : (γ*b-ramp b)/(b/2) ≤ -(0.47:ℝ) := by
    rw [div_le_iff₀ t0]
    linarith only [wl,gg']
  have d0 : 0.14 ≤ firstSlope b β γ (b/2) (ramp b) := by
    unfold firstSlope
    linarith only [p0,rl]
  have d1 : firstSlope b β γ (b/2) (ramp b) ≤ 0.53 := by
    unfold firstSlope
    linarith only [p1,rh]
  have dn : 0 ≤ firstSlope b β γ (b/2) (ramp b) := by linarith only [d0]
  have ss : psi b β + rampG mixed b ≤ upperSlope b β (b/2) (ramp b) :=
    add_le_add le_rfl ((le_div_iff₀ (sub_pos.mpr t1)).mpr wg)
  have s0 : 0.768 ≤ psi b β + rampG mixed b := by linarith only [p0,pg,b0]
  have hk : firstSlope b β γ (b/2) (ramp b) ≤ upperSlope b β (b/2) (ramp b) := by
    linarith only [ss,d1,s0]
  have c0 : 0.89 ≤ cActual b lam ρ :=
    (by norm_num [cLower,min_def] : (0.89:ℝ) ≤ cLower 0.335).trans
      (c_lower b1 (by norm_num) hl hr')
  have cc : 0 ≤ cActual b lam ρ := by linarith only [c0]
  have cs : firstSlope b β γ (b/2) (ramp b) ≤
      cActual b lam ρ * (firstSlope b β γ (b/2) (ramp b) +
        (upperSlope b β (b/2) (ramp b)-firstSlope b β γ (b/2) (ramp b))*1) := by
    rw [mul_one,add_sub_cancel]
    linarith only [d1,mul_le_mul c0 (s0.trans ss) (by norm_num) cc]
  have ul : 0.60*b ≤ lam*b :=
    mul_le_mul_of_nonneg_right ((by norm_num : (0.60:ℝ) ≤ 1/1.64).trans hl) b0.le
  have uh := mul_le_mul_of_nonneg_right hl' b0.le
  have um : lam*b ≤ 0.208 := by linarith only [b1,uh]
  have u0 : 0 ≤ lam*b := by linarith only [ul,b0]
  have sq : (lam*b)^2/2 ≤ 0.07*b := by
    linarith only [mul_le_mul_of_nonneg_right um u0,uh,b0]
  have pi : b/2 ≤ π := by linarith only [ch.second,sq,ul,b0]
  have z : ζ ≤ b/2 := by linarith only [ch.second,ch.short,sq,b0]
  have gp : γ*b ≤ firstSlope b β γ (b/2) (ramp b)*π := by
    linarith only [mul_le_mul d0 pi t0.le dn,gg',b0]
  have un : 0 ≤ rampU mixed b lam β := mul_nonneg (by linarith only [um]) (by linarith only [s0])
  have ui : rampU mixed b lam β ≤ initial b lam β (b/2) (ramp b) :=
    mul_le_mul_of_nonneg_left ss (by linarith only [um])
  have hv : psi b β + γ*b ≤ 2*rampU mixed b lam β := by
    unfold rampU
    linarith only [pg,gg',b0,s0,mul_le_mul_of_nonneg_right um
      (show 0 ≤ psi b β + rampG mixed b by linarith only [s0])]
  obtain ⟨cap,gap⟩ := rate_limits (by linarith only [b1] : b ≤ 0.90) hr hr'
    (by linarith only [hl] : 0 ≤ lam) (le_refl _)
  exact ⟨⟨t0.le,t1.le⟩,dn,hk,un,through_sixty ch t0 t1 z gg dn hk gp zero_le_one le_rfl
    (by linarith only [sq,ul,b0]) cc cs ui hv,cap,gap⟩

end Reservations.Exterior.Score
