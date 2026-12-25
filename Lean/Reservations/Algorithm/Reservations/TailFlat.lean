import Reservations.TailCore

/-!
# The twelve fixed-threshold intervals up to 0.60

A rectangle enclosure replaces the ratio/interpolation argument. The
interval from 0.36 to 0.42 is split once, at 0.365. The verification
uses rational endpoints in ℝ, with q and c rounded down to six places.
-/

noncomputable section
namespace Reservations.Exterior.Score
set_option maxHeartbeats 1000000

def FlatCheck (l h t wl wh βl βh γ c q : ℝ) : Prop :=
  0.275 ≤ l ∧ h ≤ 0.60 ∧ 0.163 ≤ t ∧ t ≤ 0.275 ∧
  0 ≤ γ ∧ γ ≤ 0.021 ∧ 0 ≤ wl ∧ 0 ≤ βl ∧ 0 ≤ q ∧ q ≤ 1 ∧
  0 ≤ c ∧ c ≤ 1 ∧ c ≤ cLower h ∧
  q*((l/1.64)^2/2) ≤ l/1.64-t ∧ q*((0.62*h)^2/2) ≤ 0.62*h-t ∧
  0.12 ≤ 0.999999-βh*h+(γ*l-wh)/t ∧
  0 ≤ wl/(1-t)+(wl-γ*h)/t ∧ γ*h ≤ wl/(1-t) ∧
  let d := 0.999999-βl*l+(γ*h-wl)/t
  d ≤ c*(d+(wl/(1-t)+(wl-γ*h)/t)*q)

inductive Flat : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | row0 : Flat 0.275 0.3 0.163 0.098 0.098 0.53 0.69 0.021
  | row1 : Flat 0.3 0.33 0.18 0.105 0.105 0.53 0.69 0.021
  | row2 : Flat 0.33 0.355 0.2 0.1215 0.1215 0.53 0.69 0.021
  | row3 : Flat 0.355 0.4 0.2 0.124 0.124 0.53 0.69 0.021
  | row4 : Flat 0.4 0.5 0.2 0.092 0.09725 0.53 0.69 0
  | row5 : Flat 0.5 0.6 0.2 0.0795 0.092 0.53 0.69 0
  | row6 : Flat 0.335 0.355 0.2 0.105 0.105 0.516 0.516 0.015
  | row7 : Flat 0.355 0.36 0.212 0.1105 0.1105 0.516 0.516 0.015
  | row8 : Flat 0.36 0.365 0.218 0.11775 0.11775 0.516 0.516 0.015
  | row9 : Flat 0.365 0.42 0.218 0.11775 0.11775 0.516 0.516 0.015
  | row10 : Flat 0.42 0.46 0.25 0.129 0.129 0.516 0.516 0.015
  | row11 : Flat 0.46 0.495 0.265 0.131 0.131 0.516 0.516 0.015
  | row12 : Flat 0.495 0.6 0.275 0.122 0.132 0.516 0.516 0.015

set_option maxHeartbeats 8500000 in
theorem flat_checked {l h t wl wh βl βh γ : ℝ} (a : Flat l h t wl wh βl βh γ) :
    ∃ c q, FlatCheck l h t wl wh βl βh γ c q := by
  cases a
  · exact ⟨0.895714,0.333096,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.891044,0.174933,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.886821,0.060238,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.85691,0.702717,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.781097,1,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.697865,1,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.886821,0.204588,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.885937,0.190514,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.882341,0.062765,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.842157,0.184157,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.812082,0.185941,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.785027,0.393724,by norm_num [FlatCheck,cLower,min_def]⟩
  · exact ⟨0.697865,0.589001,by norm_num [FlatCheck,cLower,min_def]⟩

/-- A price for an actual normalized alternate draw. -/
structure Priced (b lam ρ β γ t w π ζ U V c : ℝ) : Prop where
  threshold : 0 ≤ t ∧ t ≤ 1
  first : 0 ≤ firstSlope b β γ t w
  diff : firstSlope b β γ t w ≤ upperSlope b β t w
  nonneg : 0 ≤ U
  tails : Tails U V c (pay b β γ t w π) (pay b β γ t w ζ) (psi b β)
  cap : c ≤ 1
  gap : c ≤ 0 ∨ (ρ ≤ 1-b ∧ c*(1-b) ≤ min 1 (lam*(1+(1-b)))*((1-b)-ρ))

theorem rate_limits {b lam ρ c : ℝ} (hb : b ≤ 0.90)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073) (hl : 0 ≤ lam) (hc : c ≤ cActual b lam ρ) :
    c ≤ 1 ∧ (c ≤ 0 ∨ (ρ ≤ 1-b ∧ c*(1-b) ≤ min 1 (lam*(1+(1-b)))*((1-b)-ρ))) := by
  have hw : 0 < 1-b := by linarith
  have hρ : ρ ≤ 1-b := by linarith
  unfold cActual at hc
  constructor
  · exact hc.trans ((mul_le_of_le_one_right
      (le_min zero_le_one (mul_nonneg hl (by linarith : 0 ≤ 2-b)))
      (sub_le_self _ (div_nonneg hr hw.le))).trans (min_le_left _ _))
  · refine .inr ⟨hρ,(mul_le_mul_of_nonneg_right hc hw.le).trans ?_⟩
    rw [show 1+(1-b) = 2-b by ring,mul_assoc,sub_mul,div_mul_cancel₀ _ hw.ne',one_mul]

theorem lam_times {l h b lam : ℝ} (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62)
    (h0 : 0 ≤ l) (hb : l ≤ b) (hb' : b ≤ h) :
    l/1.64 ≤ lam*b ∧ lam*b ≤ 0.62*h := by
  rw [show l/1.64 = 1/1.64*l by ring]
  exact ⟨mul_le_mul hl hb h0 (by linarith),mul_le_mul hl' hb' (h0.trans hb) (by norm_num)⟩

set_option maxHeartbeats 1800000 in
theorem price_flat {l h t wl wh βl βh γ b w β lam ρ π ζ : ℝ}
    (a : Flat l h t wl wh βl βh γ)
    (bl : l ≤ b) (bh : b ≤ h) (ww : wl ≤ w) (ww' : w ≤ wh) (be : βl ≤ β) (be' : β ≤ βh)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (ch : Chances b lam π ζ) :
    Priced b lam ρ β γ t w π ζ (initial b lam β t w) (psi b β+γ*b) (cActual b lam ρ) := by
  obtain ⟨c,q,hh⟩ := flat_checked a
  obtain ⟨ll,hh,tt,tt',g0,g1,_,e0,q0,q1,c0,c1,c2,q2,q3,d2,k2,y2,last⟩ := hh
  have t0 : 0 < t := by linarith only [tt]
  have t1 : t < 1 := by linarith only [tt']
  have l0 : 0 ≤ l := by linarith only [ll]
  have b0 := l0.trans bl
  have b1 := bh.trans hh
  have bb := mul_le_mul be bl l0 (e0.trans be)
  have bb' := mul_le_mul be' bh b0 ((e0.trans be).trans be')
  have gg := mul_le_mul_of_nonneg_left bl g0
  have gg' := mul_le_mul_of_nonneg_left bh g0
  have d0 : 0.12 ≤ firstSlope b β γ t w := d2.trans
    (add_le_add (sub_le_sub_left bb' _) (div_le_div_of_nonneg_right (sub_le_sub gg ww') t0.le))
  have dn : 0 ≤ firstSlope b β γ t w := by linarith only [d0]
  have d1 : firstSlope b β γ t w ≤ 0.999999-βl*l+(γ*h-wl)/t :=
    add_le_add (sub_le_sub_left bb _) (div_le_div_of_nonneg_right (sub_le_sub gg' ww) t0.le)
  have wg := div_le_div_of_nonneg_right ww (sub_nonneg.mpr t1.le)
  have k1 : wl/(1-t)+(wl-γ*h)/t ≤ upperSlope b β t w - firstSlope b β γ t w := by
    unfold upperSlope firstSlope
    have r := div_le_div_of_nonneg_right (sub_le_sub ww gg') t0.le
    rw [show (γ*b-w)/t = -((w-γ*b)/t) by ring]
    linarith only [r,wg]
  have k0 := sub_nonneg.mp (k2.trans k1)
  have sn := dn.trans k0
  have cc := c2.trans (c_lower bh (by linarith only [hh]) hl hr')
  have r := compare_rate cc c0 c1 dn d1 k1 k2 q0 last
  obtain ⟨u,u'⟩ := lam_times hl hl' l0 bl bh
  have ulo : 0.275/1.64 ≤ lam*b :=
    (div_le_div_of_nonneg_right ll (by norm_num : (0:ℝ) ≤ 1.64)).trans u
  have uhi : lam*b ≤ 0.372 := by linarith only [u',hh]
  have pi : 0.15 ≤ π := by
    apply le_trans _ (pi_lower ch ulo (by linarith only [uhi]))
    norm_num
  have z : ζ ≤ t := by
    have h0 : 0 ≤ lam*b := by linarith only [ch.pi0,ch.z0,ch.short]
    linarith only [ch.short,ch.second,tt,pow_le_pow_left₀ h0 uhi 2]
  have gp : γ*b ≤ firstSlope b β γ t w * π :=
    (mul_le_mul g1 b1 b0 (by norm_num)).trans
      ((by norm_num : (0.021:ℝ)*0.60 ≤ 0.12*0.15).trans
        (mul_le_mul d0 pi (by norm_num) dn))
  have hv : psi b β + γ*b ≤ 2*initial b lam β t w := by
    have h : psi b β + γ*b ≤ upperSlope b β t w := add_le_add le_rfl (gg'.trans (y2.trans wg))
    unfold initial
    linarith only [h,mul_le_mul_of_nonneg_right uhi sn,sn]
  obtain ⟨cap,gap⟩ := rate_limits (by linarith only [b1] : b ≤ 0.90) hr hr'
    (by linarith only [hl] : 0 ≤ lam) (le_refl _)
  exact ⟨⟨t0.le,t1.le⟩,dn,k0,mul_nonneg (by linarith only [uhi]) sn,
    through_sixty ch t0 t1 z (mul_nonneg g0 b0) dn k0 gp q0 q1
      (clip_fraction q0 u u' q2 q3) (c0.trans cc) r le_rfl hv,cap,gap⟩

end Reservations.Exterior.Score
