import Reservations.CertKernel
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The nonmixed table of Lemma 5.4

This file covers the continuous mass parameter by the 21 entries of
`CertKernel.specs` and two analytic zero-mass endpoints. It uses weaker
pair charges only along the two ramp intervals. When the removal rate is
fixed, the exact second-order charge is retained.

The result `table_cover` supplies endpoint indices and interpolation weights.
The analytic inequalities at the positive endpoints are separate.
-/

noncomputable section
namespace Reservations.Exterior.PanelChart
set_option maxHeartbeats 2200000

structure Knot where
  b : ℝ
  r : ℝ
  w : ℝ
  a : ℝ
  bonus : ℝ
  ramp : Bool

def decode (t : CertKernel.Spec) : Knot :=
  ⟨t.bN / (t.bD : ℝ), t.rN / (t.rD : ℝ), t.WN / (t.WD : ℝ), t.capN / (t.capD : ℝ),
   0.53 - t.betaN / (t.betaD : ℝ), t.ramp⟩

def zeroFlat : Knot := ⟨0, 0, 0, 1, 0, false⟩

def zeroRamp : Knot := ⟨0, 0, 0, 0.40, 0, true⟩

def table : List Knot := [
  zeroFlat, zeroRamp,
  ⟨1,     0,     0,      1,    0,     false⟩,
  ⟨0.275, 0,     0,      0.40, 0.021, false⟩,
  ⟨0.40,  0,     0,      0.40, 0.021, false⟩,
  ⟨0.20,  0.10,  0.06,   0.40, 0,     true⟩,
  ⟨0.34,  0.17,  0.085,  0.40, 0,     true⟩,
  ⟨0.275, 0.163, 0.098,  0.40, 0,     false⟩,
  ⟨0.30,  0.163, 0.098,  0.40, 0,     false⟩,
  ⟨0.30,  0.18,  0.105,  0.40, 0,     false⟩,
  ⟨0.33,  0.18,  0.105,  0.40, 0,     false⟩,
  ⟨0.33,  0.20,  0.1215, 0.40, 0,     false⟩,
  ⟨0.355, 0.20,  0.1215, 0.40, 0,     false⟩,
  ⟨0.355, 0.20,  0.124,  0.40, 0,     false⟩,
  ⟨0.40,  0.20,  0.124,  0.40, 0,     false⟩,
  ⟨0.40,  0.20,  0.09725,0.50, 0,     false⟩,
  ⟨0.50,  0.20,  0.092,  0.50, 0,     false⟩,
  ⟨0.50,  0.20,  0.092,  0.60, 0,     false⟩,
  ⟨0.60,  0.20,  0.0795, 0.60, 0,     false⟩,
  ⟨0.60,  0.20,  0.0795, 1,    0,     false⟩,
  ⟨0.90,  0.20,  0.0395, 1,    0,     false⟩,
  ⟨0.90,  0.125, 0.045,  1,    0,     false⟩,
  ⟨1,     0.125, 0.035,  1,    0,     false⟩]

theorem table_eq :
    table = zeroFlat :: zeroRamp :: CertKernel.specs.map decode := by
  norm_num [table, CertKernel.specs, decode]

def T (b : ℝ) : ℝ :=
  if b ≤ 0.275 then b/2
  else if b ≤ 0.30 then 0.163
  else if b ≤ 0.33 then 0.18
  else if b ≤ 0.90 then 0.20
  else 0.125

def W (b : ℝ) : ℝ :=
  if b ≤ 0.275 then
    if b ≤ 0.20 then 0.30*b else 0.060+0.025*(b-0.20)/0.14
  else if b ≤ 0.30 then 0.098
  else if b ≤ 0.33 then 0.105
  else if b ≤ 0.355 then 0.1215
  else if b ≤ 0.40 then 0.124
  else if b ≤ 0.50 then 0.09725-0.0525*(b-0.40)
  else if b ≤ 0.60 then 0.092-0.125*(b-0.50)
  else if b ≤ 0.90 then 0.0795-0.04*(b-0.60)/0.30
  else 0.135-0.10*b

def bonus (b : ℝ) : ℝ := if b ≤ 0.275 then 0 else if b ≤ 0.40 then 0.021 else 0

/-- The cap is determined before any particular choice of the ordered trials. -/
def cap (b r : ℝ) : ℝ :=
  if r = 0 then if b ≤ 0.275 then 1 else if b ≤ 0.40 then 0.40 else 1
  else if b ≤ 0.40 then 0.40 else if b ≤ 0.50 then 0.50 else if b ≤ 0.60 then 0.60 else 1

def price (β b r w g : ℝ) := (1-r) * (1-(β-g)*b) + w

def target (β b r : ℝ) :=
  if r = 0 then price β b 0 0 (bonus b) else price β b r (W b) 0

theorem cap_bounds {b : ℝ} (r : ℝ) (hb : b ≤ 1) : b ≤ cap b r ∧ cap b r ≤ 1 := by
  unfold cap
  split_ifs <;> constructor <;> linarith

theorem T_bounds {b : ℝ} (hb : 0 ≤ b) : 0 ≤ T b ∧ T b ≤ 0.20 := by
  unfold T
  split_ifs <;> constructor <;> linarith

theorem T_pos {b : ℝ} (hb : 0 < b) : 0 < T b := by
  unfold T
  split_ifs <;> linarith

theorem W_nonneg {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : 0 ≤ W b := by
  unfold W
  split_ifs <;> norm_num <;> linarith

/-- A single segment of the nonmixed table. The endpoints agree in their
cap, bonus and ramp flag, even at discontinuities of the tariff. -/
def Segment (b r w g a : ℝ) : Prop :=
  ∃ (flag : Bool) (l b₀ b₁ r₀ r₁ w₀ w₁ : ℝ),
    (⟨b₀, r₀, w₀, a, g, flag⟩ : Knot) ∈ table ∧
    (⟨b₁, r₁, w₁, a, g, flag⟩ : Knot) ∈ table ∧
    0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ r₀ ∧ 0 ≤ r₁ ∧
    b = (1-l)*b₀ + l*b₁ ∧ r = (1-l)*r₀ + l*r₁ ∧
    (flag = false → r₀ = r ∧ r₁ = r) ∧
    ∀ β : ℝ, 0 ≤ β → price β b r w g ≤
      (1-l)*price β b₀ r₀ w₀ g + l*price β b₁ r₁ w₁ g

private theorem weights {b b₀ b₁ w w₀ w₁ : ℝ}
    (h : b₀ < b₁) (hb₀ : b₀ ≤ b) (hb₁ : b ≤ b₁)
    (hw : (b₁-b₀)*(w-w₀) = (b-b₀)*(w₁-w₀)) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ b = (1-l)*b₀ + l*b₁ ∧ w = (1-l)*w₀ + l*w₁ := by
  have pos := sub_pos.mpr h
  refine ⟨(b-b₀)/(b₁-b₀), div_nonneg (sub_nonneg.mpr hb₀) pos.le,
    (div_le_one pos).mpr (by linarith), ?_, ?_⟩
  · field_simp; ring
  · field_simp; linarith only [hw]

theorem flat {b b₀ b₁ r w w₀ w₁ g a : ℝ}
    (h₀ : (⟨b₀, r, w₀, a, g, false⟩ : Knot) ∈ table)
    (h₁ : (⟨b₁, r, w₁, a, g, false⟩ : Knot) ∈ table)
    (h : b₀ < b₁) (hb : 0 ≤ b₀) (hr : 0 ≤ r) (hb₀ : b₀ ≤ b) (hb₁ : b ≤ b₁)
    (hw : (b₁-b₀)*(w-w₀) = (b-b₀)*(w₁-w₀)) :
    Segment b r w g a := by
  obtain ⟨l,hl,hl',hB,hW⟩ := weights h hb₀ hb₁ hw
  refine ⟨false,l,b₀,b₁,r,r,w₀,w₁,h₀,h₁,hl,hl',hb,hb.trans h.le,hr,hr,hB,
    by ring,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro β _
  rw [hB,hW]
  exact le_of_eq (by unfold price; ring)

theorem ramp {b b₀ b₁ w w₀ w₁ a : ℝ}
    (h₀ : (⟨b₀, b₀/2, w₀, a, 0, true⟩ : Knot) ∈ table)
    (h₁ : (⟨b₁, b₁/2, w₁, a, 0, true⟩ : Knot) ∈ table)
    (h : b₀ < b₁) (hb : 0 ≤ b₀) (hb₀ : b₀ ≤ b) (hb₁ : b ≤ b₁)
    (hw : (b₁-b₀)*(w-w₀) = (b-b₀)*(w₁-w₀)) :
    Segment b (b/2) w 0 a := by
  obtain ⟨l,hl,hl',hB,hW⟩ := weights h hb₀ hb₁ hw
  refine ⟨true,l,b₀,b₁,b₀/2,b₁/2,w₀,w₁,h₀,h₁,hl,hl',hb,hb.trans h.le,
    by linarith,by linarith,hB,by rw [hB]; ring,by simp,?_⟩
  intro β hβ
  rw [hB,hW]
  have hn := mul_nonneg (mul_nonneg (mul_nonneg hβ hl) (sub_nonneg.mpr hl')) (sq_nonneg (b₁-b₀))
  unfold price
  linarith only [hn]

end Reservations.Exterior.PanelChart
