import Reservations.PathMarkPrice

/-!
# Interpolation and the capped direct-edge bill
-/
noncomputable section
namespace Reservations.Paths.Direct
open Column
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem interpolate {x r a b L : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : x ≤ r*ell+(1-r)*pivot) (ha : 0 ≤ a)
    (hb : a*pivot+b ≤ L) {c : ℝ} (he : a*ell+b ≤ L+c) :
    a*x+b ≤ L+r*c := by
  have h₁ := mul_le_mul_of_nonneg_left hx ha
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr')
  have h₃ := mul_le_mul_of_nonneg_left he hr
  linarith only [h₁,h₂,h₃]

theorem profile {q : ℚ} (hq : Test q) {t δ x : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hb : (R:ℝ)*t+(R:ℝ)/(2*theta)*δ ≤ Price.lp)
    (hx : 1.25*x ≤ (R:ℝ)*t+Price.ν*δ) :
    HF x ≤ (intercept q:ℝ)+slope q*t := by
  obtain ⟨r,hr,hr',hx',he⟩ := height_le ht hd hb hx
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := checked hq
  have hh : (slope q:ℝ)*t = r*(slope q*((Price.lp:ℝ)/R)) := by rw [← he]; ring
  rw [HF,hh]
  refine max_le ?_ (interpolate hr hr' hx' (by norm_num) h₂ h₄)
  simpa using (interpolate hr hr' hx' first_nonneg (b := 0) (by simpa using h₁)
    (c := slope q*((Price.lp:ℝ)/R)) (L := (intercept q : ℝ)) (by simpa using h₃))

theorem hf_cap {e x : ℝ} (he : e ≤ (y:ℝ)) (hx : x ≤ (ell:ℝ)) : HF x+e/2 ≤ 1 := by
  have h₁ := mul_le_mul_of_nonneg_left hx first_nonneg
  have h₂ := mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 0.832)
  rw [HF,← max_add_add_right]
  apply max_le
  · have h : (2-(xiF:ℝ))*ell+(y:ℝ)/2 ≤ 1 := by norm_num [xiF,ell,y]
    linarith only [he,h₁,h]
  · have h : 0.832*(ell:ℝ)+Price.cap+(y:ℝ)/2 ≤ 1 := by
      have h := (Rat.cast_le (K := ℝ)).mpr
        (by decide +kernel : 0.832*ell+Price.cap+y/2 ≤ 1)
      norm_num at h ⊢
      exact h
    linarith only [he,h₂,h]

theorem rate_eq : Global.hiRate = (headMax:ℝ) := by
  have h : headMax = max (Price.τ+Price.wi) (R/(2*theta)) := by decide +kernel
  rw [h]
  push_cast
  rfl

theorem funded {q : ℚ} (hq : Test q) {t δ x e z : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hb : (R:ℝ)*t+(R:ℝ)/(2*theta)*δ ≤ Price.lp)
    (hx : 1.25*x ≤ (R:ℝ)*t+Price.ν*δ) (he : 0 ≤ e)
    (hz : 1-(f:ℝ)-theta-((q:ℝ)-f)/2+(theta:ℝ)*t+e/2 ≤ z) :
    HF x+e/2 ≤ z + Global.hiRate*(((q:ℝ)-f)*(z/(1-(q:ℝ)-theta))-((q:ℝ)-f)) := by
  have h := profile hq ht hd hb hx
  have hmult := (checked hq).1
  have h₁ := mul_le_mul_of_nonneg_left hz (zero_le_one.trans hmult)
  have h₂ := mul_le_mul_of_nonneg_right hmult (div_nonneg he (by norm_num : (0:ℝ) ≤ 2))
  have h₃ : z+Global.hiRate*(((q:ℝ)-f)*(z/(1-(q:ℝ)-theta))-((q:ℝ)-f)) =
      (multiplier q:ℝ)*z-(headMax:ℝ)*((q:ℝ)-f) := by
    rw [rate_eq]
    unfold multiplier
    push_cast
    ring
  rw [h₃]
  unfold intercept slope at h
  push_cast at h
  linarith only [h,h₁,h₂]

end Reservations.Paths.Direct
