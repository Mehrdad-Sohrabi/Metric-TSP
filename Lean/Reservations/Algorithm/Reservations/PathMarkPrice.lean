import Reservations.PathCover
import Reservations.PathCoefficients

/-!
# A direct edge at a mark pays its two rank prices
Use the two coordinates of a mark as barycentric weights. The only
nonzero vertices are pure t' and pure δ', giving the two exact endpoint
tests. This also handles heights below the breakpoint.
-/
noncomputable section
namespace Reservations.Paths.Direct
open Column
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def multiplier (q : ℚ) := 1+headMax*(q-f)/(1-q-theta)
def intercept (q : ℚ) := multiplier q*(1-f-theta-(q-f)/2)-headMax*(q-f)
def slope (q : ℚ) := multiplier q*theta
def pivot := 2*theta*Price.ν*ell/R
def second : ℚ := 1.168-xiF

def Test (q : ℚ) : Prop := 1 ≤ multiplier q ∧ 0 < 1-q-theta ∧
  (2-xiF)*pivot ≤ intercept q ∧ 0.832*pivot+Price.cap ≤ intercept q ∧
  (2-xiF)*ell ≤ intercept q+slope q*(Price.lp/R) ∧
  0.832*ell+Price.cap ≤ intercept q+slope q*(Price.lp/R)

instance (q : ℚ) : Decidable (Test q) := by unfold Test; infer_instance

theorem tests : Test f ∧ Test k0 ∧ Test fH ∧ 0 ≤ second ∧ 0 ≤ pivot ∧
    pivot ≤ ell ∧ 0 < Price.lp ∧ 0 ≤ Price.ν ∧
    0.832*ell+Price.cap+y/2 ≤ 1 ∧ (2-xiF)*ell+y/2 ≤ 1 := by decide +kernel

theorem checked {q : ℚ} (hq : Test q) :
    (1:ℝ) ≤ multiplier q ∧ 0 < 1-(q:ℝ)-theta ∧
    (2-(xiF:ℝ))*pivot ≤ intercept q ∧ 0.832*(pivot:ℝ)+Price.cap ≤ intercept q ∧
    (2-(xiF:ℝ))*ell ≤ (intercept q:ℝ)+slope q*((Price.lp:ℝ)/R) ∧
    0.832*(ell:ℝ)+Price.cap ≤ (intercept q:ℝ)+slope q*((Price.lp:ℝ)/R) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hq
  have h₁' := (Rat.cast_le (K := ℝ)).mpr h₁
  have h₂' := (Rat.cast_lt (K := ℝ)).mpr h₂
  have h₃' := (Rat.cast_le (K := ℝ)).mpr h₃
  have h₄' := (Rat.cast_le (K := ℝ)).mpr h₄
  have h₅' := (Rat.cast_le (K := ℝ)).mpr h₅
  have h₆' := (Rat.cast_le (K := ℝ)).mpr h₆
  push_cast at h₁' h₂' h₃' h₄' h₅' h₆'
  exact ⟨h₁',h₂',h₃',by norm_num at h₄' ⊢; exact h₄',h₅',by norm_num at h₆' ⊢; exact h₆'⟩

def HF (x : ℝ) := max ((2-(xiF:ℝ))*x) (0.832*x+Price.cap)

theorem charge_eq (x) :
    Graphic.charge 0.832 second Price.cap x = HF x := by
  rw [Graphic.charge_eq,HF]
  have he : (0.832:ℝ) + second = 2-(xiF:ℝ) := by unfold second; push_cast; ring
  rw [he]

theorem lp_pos : 0 < (Price.lp:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) < Price.lp)

theorem theta_pos : 0 < (theta:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) < theta)

theorem first_nonneg : 0 ≤ 2-(xiF:ℝ) := by norm_num [xiF]

theorem pivot_nonneg : 0 ≤ (pivot:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ pivot)

theorem beta_nn : 0 ≤ (second:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ second)

theorem height_le {t δ x : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hb : (R:ℝ)*t+(R:ℝ)/(2*theta)*δ ≤ Price.lp)
    (hx : 1.25*x ≤ (R:ℝ)*t+Price.ν*δ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x ≤ r*ell+(1-r)*pivot ∧ r*((Price.lp:ℝ)/R) = t := by
  have hR := Global.r_pos
  have hθ := theta_pos
  have hl := lp_pos
  have hν : 0 ≤ (Price.ν:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Price.ν)
  have hp := mul_nonneg (div_nonneg hR.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hθ.le)) hd
  let r := (R:ℝ)*t/Price.lp
  refine ⟨r,div_nonneg (mul_nonneg hR.le ht) hl.le,
    (div_le_one hl).mpr (by linarith only [hb,hp]),?_,by unfold r; field_simp⟩
  have he : 1.25*(r*ell+(1-r)*pivot) =
      (R:ℝ)*t+(2*(theta:ℝ)*Price.ν/R)*(Price.lp-(R:ℝ)*t) := by
    unfold r pivot
    push_cast
    have h' : (Price.lp:ℝ) = 1.25*(ell:ℝ) := by unfold Price.lp; push_cast; ring
    rw [h']
    have ho : 0 < (ell:ℝ) := by norm_num [ell]
    field_simp
  have hc := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr
    (by linarith only [hb] : (R:ℝ)/(2*theta)*δ+(R:ℝ)*t ≤ Price.lp))
    (show 0 ≤ 2*(theta:ℝ)*Price.ν/R by positivity)
  have hh : 2*(theta:ℝ)*Price.ν/R*((R:ℝ)/(2*theta)*δ) = Price.ν*δ := by field_simp
  rw [hh] at hc
  linarith only [he,hc,hx]

end Reservations.Paths.Direct
