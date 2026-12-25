import Reservations.Earned
import Reservations.Thinning
import Reservations.TrialTails

/-!
# Pricing the two extra-exit tails

The full payment and its restricted affine branches are kept distinct.
All constants here are real numbers, including the one-part-per-million
truncation reserve. The tail hypotheses follow from actual independent
Bernoulli variables.
-/

noncomputable section
namespace Reservations.Exterior.Score
open Finset Single
open Exchange.Trial
set_option maxHeartbeats 950000

structure Chances (b lam π ζ : ℝ) : Prop where
  pi0 : 0 ≤ π
  z0 : 0 ≤ ζ
  short : ζ ≤ lam*b - π
  second : lam*b-π ≤ (lam*b)^2/2
  mid : 0.60 ≤ b → ζ ≤ 0.155*b^2
  high : 0.90 ≤ b → ζ ≤ 0.145*b^2

theorem chances {I : Type} [DecidableEq I] {D : Finset I} {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) {lam b : ℝ}
    (hl : lam ≤ 0.62) (hb : 0 ≤ b) (hb' : b ≤ 1) (mean : ∑ i ∈ D, r i = lam*b) :
    Chances b lam (tail D r 1) (tail D r 2) := by
  obtain ⟨a,h,_,_,m,z⟩ := estimates hr hl hb hb' mean
  exact ⟨nonneg hr (by decide),nonneg hr le_rfl,a,h,m,z⟩

def cLower (b : ℝ) := min 1 ((2-b)/1.64) * (1-0.073/(1-b))
def cActual (b lam ρ : ℝ) := min 1 (lam*(2-b)) * (1-ρ/(1-b))
def psi (b β : ℝ) := 0.999999-β*b
def firstSlope (b β γ T W : ℝ) := psi b β + (γ*b-W)/T
def upperSlope (b β T W : ℝ) := psi b β + W/(1-T)
def pay (b β γ T W z : ℝ) :=
  payment (upperSlope b β T W) (upperSlope b β T W-firstSlope b β γ T W) T z
def initial (b lam β T W : ℝ) := (1-lam*b)*upperSlope b β T W

theorem c_lower {b h lam ρ : ℝ} (hb : b ≤ h) (hh : h ≤ 0.9)
    (hl : 1/1.64 ≤ lam) (hr : ρ ≤ 0.073) : cLower h ≤ cActual b lam ρ := by
  have hb' : 0 < 1-b := by linarith
  have hh' : 0 < 1-h := by linarith
  have hc : 0.073/(1-h) ≤ 1 := by rw [div_le_one hh']; linarith
  unfold cLower cActual
  apply mul_le_mul _ _ (sub_nonneg.mpr hc)
    (le_min zero_le_one (mul_nonneg (by linarith) (by linarith)))
  · apply min_le_min le_rfl
    rw [show (2-h)/1.64 = (1/1.64)*(2-h) by ring]
    exact mul_le_mul hl (by linarith) (by linarith) (by linarith)
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ hb' hh']
    linarith only [mul_le_mul_of_nonneg_right hr hh'.le,hb]

theorem pay_identity {b β γ T W : ℝ} (ht : 0 < T) (ht' : T < 1) :
    upperSlope b β T W - (upperSlope b β T W-firstSlope b β γ T W)*T =
      psi b β + γ*b := by
  have h1 : 0 < 1-T := by linarith
  unfold upperSlope firstSlope
  field_simp
  ring

theorem pay_low {b β γ T W z : ℝ} (ht : 0 < T) (ht' : T < 1) (hz : z ≤ T) :
    pay b β γ T W z = psi b β + γ*b - firstSlope b β γ T W*z := by
  rw [pay,payment,max_eq_right (sub_nonneg.mpr hz),← pay_identity (b:=b) (β:=β) (γ:=γ) (W:=W) ht ht']
  ring

theorem pay_high {b β γ T W z : ℝ} (hz : T ≤ z) :
    pay b β γ T W z = upperSlope b β T W * (1-z) := by
  rw [pay,payment,max_eq_left (sub_nonpos.mpr hz),mul_zero,sub_zero]

theorem pay_ceiling {b β γ T W z : ℝ} (ht : 0 < T) (ht' : T < 1)
    (hk : firstSlope b β γ T W ≤ upperSlope b β T W)
    (h : γ*b ≤ firstSlope b β γ T W*z) : pay b β γ T W z ≤ psi b β := by
  have he := pay_identity (b:=b) (β:=β) (γ:=γ) (W:=W) ht ht'
  unfold pay payment
  linarith only [h,he,mul_le_mul_of_nonneg_left (le_max_right 0 (T-z)) (sub_nonneg.mpr hk)]

/-- The clipping fraction q is certified on both ends of a mean interval.
    Convexity of the square then covers the entire interval. -/
theorem clip_fraction {q u v w T : ℝ} (hq : 0 ≤ q) (hv : v ≤ u) (hw : u ≤ w)
    (hl : q*(v^2/2) ≤ v-T) (hh : q*(w^2/2) ≤ w-T) :
    q*(u^2/2) ≤ u-T := by
  rcases (hv.trans hw).eq_or_lt with h|h
  · rwa [show u = v by linarith]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hv),
    mul_nonneg hq (mul_nonneg (sub_nonneg.mpr (hv.trans hw))
      (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)))]

/-- Lower bound on the amount available to compensate for a second exit. -/
theorem tail_gain {b lam π ζ β γ T W q : ℝ} (h : Chances b lam π ζ)
    (hk : firstSlope b β γ T W ≤ upperSlope b β T W)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : q*((lam*b)^2/2) ≤ lam*b-T) :
    (firstSlope b β γ T W + (upperSlope b β T W - firstSlope b β γ T W)*q)*(lam*b-π) ≤
      pay b β γ T W π - initial b lam β T W := by
  have hz : 0 ≤ lam*b-π := h.z0.trans h.short
  have hmin : q*(lam*b-π) ≤ (lam*b-π) - max 0 (T-π) := by
    apply le_sub_iff_add_le.mpr
    rw [add_max]
    exact max_le (by simpa using mul_le_of_le_one_left hz hq')
      (by linarith only [hc,mul_le_mul_of_nonneg_left h.second hq])
  unfold pay payment initial
  linarith only [mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hk)]


theorem through_sixty {b lam π ζ β γ T W q c U : ℝ} (h : Chances b lam π ζ)
    (ht : 0 < T) (ht' : T < 1) (hζ : ζ ≤ T) (hγ : 0 ≤ γ*b)
    (hd : 0 ≤ firstSlope b β γ T W)
    (hk : firstSlope b β γ T W ≤ upperSlope b β T W)
    (hπ : γ*b ≤ firstSlope b β γ T W*π)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : q*((lam*b)^2/2) ≤ lam*b-T)
    (hc0 : 0 ≤ c)
    (hc1 : firstSlope b β γ T W ≤
      c*(firstSlope b β γ T W + (upperSlope b β T W - firstSlope b β γ T W)*q))
    (hU : U ≤ initial b lam β T W) (hv : psi b β + γ*b ≤ 2*U) :
    Tails U (psi b β + γ*b) c (pay b β γ T W π) (pay b β γ T W ζ) (psi b β) := by
  have h1 := tail_gain h hk hq hq' hc
  have h0 := h.z0.trans h.short
  have hh := pay_ceiling ht ht' hk hπ
  have h2 : U ≤ pay b β γ T W π := by
    have nn := mul_nonneg (add_nonneg hd (mul_nonneg (sub_nonneg.mpr hk) hq)) h0
    linarith only [nn,h1,hU]
  refine ⟨h2,hh,?_,h2.trans (hh.trans (le_add_of_nonneg_right hγ)),hv⟩
  rw [pay_low ht ht' hζ]
  linarith only [mul_le_mul_of_nonneg_right hc1 h0,mul_le_mul_of_nonneg_left h.short hd,
    mul_le_mul_of_nonneg_left h1 hc0,mul_le_mul_of_nonneg_left hU hc0]

theorem compare_rate {c0 c d d0 k k0 q : ℝ}
    (hc : c0 ≤ c) (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1) (hd : 0 ≤ d) (hd0 : d ≤ d0)
    (hk : k0 ≤ k) (hk0 : 0 ≤ k0) (hq : 0 ≤ q)
    (h : d0 ≤ c0*(d0+k0*q)) : d ≤ c*(d+k*q) := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hq) hc0
  have h2 := mul_le_mul_of_nonneg_left hd0 (sub_nonneg.mpr hc1)
  have h3 := mul_le_mul_of_nonneg_right hc (add_nonneg hd (mul_nonneg (hk0.trans hk) hq))
  linarith only [h,h1,h2,h3]

theorem pi_lower {l b lam π ζ : ℝ} (h : Chances b lam π ζ)
    (hu : l ≤ lam*b) (hu' : lam*b ≤ 1) : l-l^2/2 ≤ π := by
  linarith only [h.second,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2-l-lam*b by linarith)]

end Reservations.Exterior.Score
