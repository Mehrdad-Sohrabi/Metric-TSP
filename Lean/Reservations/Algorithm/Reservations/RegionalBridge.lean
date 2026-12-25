import Reservations.RegionalInterpolation
import Reservations.TailCredit

/-!
# Identification with the regional tail prices

The independent expression checker and the probability argument use the
same two schedules, including at every jump and at the high-share switch.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def β : Mode → ℝ
  | .mixed => 0.516
  | .high => 0.69
  | _ => 0.53

def γ (mixed : Bool) (z : ℝ) :=
  if mixed then (0.015:ℝ) else if z ≤ 0.275 then 0 else if z ≤ 0.40 then 0.021 else 0

def mixed (m : Mode) := decide (m = .mixed)
def extraG (mix : Bool) (z : ℝ) := if mix then mixedG.val z else plainG.val z
def upper (mix : Bool) (z e : ℝ) := Score.psi z e + extraG mix z
def limit (mix : Bool) (z e : ℝ) := Score.psi z e + γ mix z*z
def lower (mix : Bool) (z e : ℝ) := (1-Λ*z)*upper mix z e
def ordinaryFallback (mix : Bool) (z e : ℝ) :=
  if mix then limit mix z e - 0.20*surplus86 z
  else Score.psi z e-0.155*z^2*(Score.psi z e-4*extraG mix z-nonRate z*upper mix z e)
def fallback (mix : Bool) (z e : ℝ) :=
  if z ≤ 0.60 then limit mix z e else if z ≤ 0.90 then ordinaryFallback mix z e
  else (1-lastCut z Λ)*upper mix z e
def strongFallback (mix : Bool) (z e : ℝ) := (1-0.145*z^2)*upper mix z e

def menu (mix : Bool) (z e : ℝ) :=
  if mix then mixedPlan z Λ ρ else plainPlan z Λ ρ e

theorem val_beta (m : Mode) (z : ℝ) : (beta m).val z = β m := by
  cases m <;> norm_num [beta,β]

theorem val_gamma (m : Mode) (z : ℝ) : (gamma m).val z = γ (mixed m) z := by
  cases m <;> norm_num [gamma,γ,mixed]

theorem val_psi (m : Mode) (z : ℝ) : (psi m).val z = Score.psi z (β m) := by
  norm_num [psi,Score.psi,val_beta]

theorem val_bar (m : Mode) (z : ℝ) : (bar m).val z = limit (mixed m) z (β m) := by
  simp [bar,val_psi,val_gamma,limit]

theorem val_G (m : Mode) (z : ℝ) : (G m).val z = extraG (mixed m) z := by
  cases m <;> simp [G,extraG,mixed]

theorem val_S (m : Mode) (z : ℝ) : (S m).val z = upper (mixed m) z (β m) := by
  simp [S,upper,val_psi,val_G]

theorem val_U (m : Mode) (z : ℝ) : (U m).val z = lower (mixed m) z (β m) := by
  simp [U,lower,val_S]

theorem val_Vplus (m : Mode) (z : ℝ) :
    (Vplus m).val z = strongFallback (mixed m) z (β m) := by
  norm_num [Vplus,strongFallback,val_S]
  ring_nf; simp

theorem val_rate (z : ℝ) : c.val z = nonRate z := by
  have h : z-0.60-max 0 (z-0.80) = min (z-0.60) 0.20 := by
    rw [show z-0.80 = z-0.60-0.20 by ring,clip_eq]
  norm_num [c,nonRate,surplus86] at h ⊢
  rw [h]

theorem val_middle (m : Mode) (z : ℝ) :
    (middleV m).val z = ordinaryFallback (mixed m) z (β m) := by
  unfold middleV ordinaryFallback
  by_cases h : m = .mixed
  · norm_num [h,mixed,val_bar,surplus86]
  · norm_num [h,mixed,val_psi,val_G,val_rate,val_S]
    ring_nf; simp

theorem val_V (m : Mode) (z : ℝ) :
    (V m).val z = fallback (mixed m) z (β m) := by
  have h (a d : ℝ) : 1-a-max 0 (d-a) = 1-max a d := by
    rcases le_total a d with le|le
    · rw [max_eq_right le,max_eq_right (sub_nonneg.mpr le)]
      ring
    · rw [max_eq_left le,max_eq_left (sub_nonpos.mpr le),sub_zero]
  norm_num [V,fallback,val_bar,val_middle,val_S]
  rw [h]
  norm_num [v,lastCut]
  ring_nf

end Reservations.Exterior.Controls.Region
