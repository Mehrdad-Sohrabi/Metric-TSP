import Reservations.TailFlat

/-!
# The 0.60 to 0.90 middle intervals

Here the first tail is entirely on the upper branch, and the second
is entirely on the lower branch. This isolates the only correction
needed to the fallback price.
-/
noncomputable section
namespace Reservations.Exterior.Score
set_option maxHeartbeats 1300000

theorem c_middle {b c : ℝ} (bl : 0.60 ≤ b) (bh : b ≤ 0.90)
    (h : 1.64*c*(1-b) ≤ (2-b)*(1-b-0.073)) : c ≤ cLower b := by
  have hw : 0 < 1-b := by linarith
  have ha : (2-b)/1.64 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
  unfold cLower
  rw [min_eq_right ha,show (2-b)/1.64 * (1-0.073/(1-b)) =
    (2-b)*(1-b-0.073)/(1.64*(1-b)) by field_simp,
    le_div_iff₀ (mul_pos (by norm_num) hw)]
  linarith only [h]

theorem middle_chances {b lam π ζ : ℝ} (bl : 0.60 ≤ b) (bh : b ≤ 0.90)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (ch : Chances b lam π ζ) :
    0.25 ≤ π ∧ ζ ≤ 0.156 ∧ lam*b ≤ 0.558 ∧ 0.36 ≤ lam*b := by
  obtain ⟨u,u'⟩ := lam_times hl hl' (by norm_num) bl bh
  have u0 : 0.36 ≤ lam*b := (by norm_num : (0.36:ℝ) ≤ 0.60/1.64).trans u
  have u1 : lam*b ≤ 0.558 := by linarith only [u']
  refine ⟨?_,?_,u1,u0⟩
  · linarith only [pi_lower ch u0 (by linarith)]
  · linarith only [ch.short,ch.second,pow_le_pow_left₀ (by linarith : 0 ≤ lam*b) u1 2]

theorem middle_price {b β γ t w lam ρ π ζ c V : ℝ}
    (bl : 0.60 ≤ b) (bh : b ≤ 0.90)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (ch : Chances b lam π ζ)
    (t0 : 0.20 ≤ t) (t1 : t ≤ 0.25)
    (c0 : 0 ≤ c) (c1 : c ≤ cActual b lam ρ)
    (d0 : 0 ≤ firstSlope b β γ t w) (hk : firstSlope b β γ t w ≤ upperSlope b β t w)
    (gp : γ*b ≤ firstSlope b β γ t w * π)
    (fallback : (firstSlope b β γ t w-c*upperSlope b β t w)*ζ ≤ psi b β+γ*b-V)
    (v0 : initial b lam β t w ≤ V) (v1 : V ≤ 2*initial b lam β t w) :
    Priced b lam ρ β γ t w π ζ (initial b lam β t w) V c := by
  obtain ⟨pi,z,u,_⟩ := middle_chances bl bh hl hl' ch
  have sn := d0.trans hk
  obtain ⟨cap,gap⟩ := rate_limits bh hr hr' (by linarith only [hl]) c1
  have h0 : 0 < t := by linarith only [t0]
  have h1 : t < 1 := by linarith only [t1]
  refine ⟨⟨h0.le,h1.le⟩,d0,hk,mul_nonneg (by linarith only [u]) sn,⟨?_,
    pay_ceiling h0 h1 hk gp,?_,⟨v0,v1⟩⟩,cap,gap⟩
  · rw [pay_high (t1.trans pi),initial,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [ch.short,ch.z0]) sn
  · rw [pay_high (t1.trans pi),pay_low h0 h1 (by linarith only [z,t0]),initial]
    linarith only [fallback,mul_le_mul_of_nonneg_left ch.short (mul_nonneg c0 sn)]

def surplus86 (b : ℝ) := max 0 (b-0.86)

theorem mixed_rate {b lam ρ : ℝ} (bl : 0.60 ≤ b) (bh : b ≤ 0.90)
    (hl : 1/1.64 ≤ lam) (hr : ρ ≤ 0.073) :
    (b ≤ 0.75 → 0.5 ≤ cActual b lam ρ) ∧ 0.25-2*surplus86 b ≤ cActual b lam ρ := by
  constructor
  · intro h
    exact (by norm_num [cLower,min_def] : (0.5:ℝ) ≤ cLower 0.75).trans
      (c_lower h (by norm_num) hl hr)
  by_cases h : b ≤ 0.86
  · rw [surplus86,max_eq_left (sub_nonpos.mpr h)]
    exact (by norm_num [cLower,min_def] : (0.25:ℝ)-2*0 ≤ cLower 0.86).trans
      (c_lower h (by norm_num) hl hr)
  have h' := le_of_not_ge h
  rw [surplus86,max_eq_right (sub_nonneg.mpr h')]
  apply le_trans _ (c_lower (le_refl b) (by linarith only [bh]) hl hr)
  apply c_middle bl bh
  linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr bh),h',bh]

inductive MixedMiddle : ℝ → ℝ → ℝ → Prop where
  | first {b : ℝ} (l : 0.60 ≤ b) (h : b ≤ 0.70) :
      MixedMiddle b 0.25 (0.122-0.11*(b-0.60))
  | second {b : ℝ} (l : 0.70 ≤ b) (h : b ≤ 0.75) :
      MixedMiddle b 0.25 (0.111-0.16*(b-0.70))
  | third {b : ℝ} (l : 0.75 ≤ b) (h : b ≤ 0.90) :
      MixedMiddle b 0.20 (0.105-(8/75)*(b-0.75))

theorem mixed_bounds {b t w : ℝ} (h : MixedMiddle b t w) :
    0.60 ≤ b ∧ b ≤ 0.90 ∧ 0.20 ≤ t ∧ t ≤ 0.25 ∧
    0.14 ≤ firstSlope b 0.516 0.015 t w ∧
    firstSlope b 0.516 0.015 t w ≤ 0.32 ∧
    (0.75 < b → firstSlope b 0.516 0.015 t w ≤ 0.16) ∧
    0.64 ≤ upperSlope b 0.516 t w ∧
    0.111 ≤ w/(1-t) ∧ w/(1-t) ≤ 0.17 := by
  cases h <;> norm_num [firstSlope,upperSlope,psi] <;> (repeat' first | apply And.intro | intro) <;> linarith

def mixedV (b : ℝ) := psi b 0.516+0.015*b-0.20*surplus86 b

theorem price_mixed {b t w lam ρ π ζ : ℝ} (h : MixedMiddle b t w)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (ch : Chances b lam π ζ) :
    Priced b lam ρ 0.516 0.015 t w π ζ (initial b lam 0.516 t w) (mixedV b)
      (cActual b lam ρ) := by
  obtain ⟨bl,bh,tt,tt',d0,d1,d2,s0,g0,g1⟩ := mixed_bounds h
  obtain ⟨pi,z,u1,u0⟩ := middle_chances bl bh hl hl' ch
  obtain ⟨e,l⟩ := mixed_rate bl bh hl hr'
  have x0 : 0 ≤ surplus86 b := le_max_left _ _
  have x1 : surplus86 b ≤ 0.04 := max_le (by norm_num) (by linarith)
  have cc : 0 ≤ cActual b lam ρ := by linarith only [x1,l]
  have sn : 0 ≤ upperSlope b 0.516 t w := by linarith only [s0]
  have dn : 0 ≤ firstSlope b 0.516 0.015 t w := by linarith only [d0]
  have hh : firstSlope b 0.516 0.015 t w -
      cActual b lam ρ*upperSlope b 0.516 t w ≤ 1.28*surplus86 b := by
    by_cases hb : b ≤ 0.75
    · linarith only [mul_le_mul (e hb) s0 (by norm_num) cc,d1,x0]
    · linarith only [mul_le_mul l s0 (by norm_num) cc,d2 (lt_of_not_ge hb)]
  apply middle_price bl bh hl hl' hr hr' ch tt tt' cc le_rfl dn (by linarith only [d1,s0])
  · linarith only [mul_le_mul d0 pi (by norm_num) dn,bh]
  · unfold mixedV
    linarith only [mul_le_mul hh z ch.z0 (by positivity),x0]
  · have h0 := mul_le_mul_of_nonneg_right u0 sn
    unfold mixedV initial
    unfold upperSlope psi at h0 ⊢
    linarith only [h0,x1,bl,bh,g1]
  · have h1 := mul_le_mul_of_nonneg_right u1 sn
    unfold mixedV initial
    unfold upperSlope psi at h1 ⊢
    linarith only [h1,x0,bl,bh,g0]

end Reservations.Exterior.Score
