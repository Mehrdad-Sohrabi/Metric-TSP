import Reservations.EndpointTariff

/-!
# The mixed interpolation table of §5.4
At zero removal the payment uses the bonus 0.015 and cap 1.
At the positive endpoint the ramp ends at 0.335. The two neighboring
constant-T intervals at 0.70 share one endpoint.
-/
noncomputable section
namespace Reservations.Exterior.MixedChart
open PanelChart (Knot price LawData)
set_option maxHeartbeats 4800000

def zeroFlat : Knot := ⟨0, 0, 0, 1, 0.015, false⟩
def zeroRamp : Knot := ⟨0, 0, 0, 0.40, 0, true⟩

def table : List Knot := [
  zeroFlat, zeroRamp,
  ⟨1, 0, 0, 1, 0.015, false⟩,
  ⟨0.20, 0.10, 0.06, 0.40, 0, true⟩,
  ⟨0.34, 0.17, 0.085, 0.40, 0, true⟩,
  ⟨0.335, 0.20, 0.105, 0.40, 0, false⟩,
  ⟨0.355, 0.20, 0.105, 0.40, 0, false⟩,
  ⟨0.355, 0.212, 0.1105, 0.45, 0, false⟩,
  ⟨0.36, 0.212, 0.1105, 0.45, 0, false⟩,
  ⟨0.36, 0.218, 0.11775, 0.45, 0, false⟩,
  ⟨0.42, 0.218, 0.11775, 0.45, 0, false⟩,
  ⟨0.42, 0.25, 0.129, 0.495, 0, false⟩,
  ⟨0.46, 0.25, 0.129, 0.495, 0, false⟩,
  ⟨0.46, 0.265, 0.131, 0.495, 0, false⟩,
  ⟨0.495, 0.265, 0.131, 0.495, 0, false⟩,
  ⟨0.495, 0.275, 0.132, 0.60, 0, false⟩,
  ⟨0.60, 0.275, 0.122, 0.60, 0, false⟩,
  ⟨0.60, 0.25, 0.122, 0.80, 0, false⟩,
  ⟨0.70, 0.25, 0.111, 0.80, 0, false⟩,
  ⟨0.75, 0.25, 0.103, 0.80, 0, false⟩,
  ⟨0.75, 0.20, 0.105, 0.90, 0, false⟩,
  ⟨0.90, 0.20, 0.089, 0.90, 0, false⟩,
  ⟨0.90, 0.125, 0.070, 1, 0, false⟩,
  ⟨1, 0.125, 0.066, 1, 0, false⟩]

def T (b : ℝ) : ℝ :=
  if b ≤ 0.335 then b/2
  else if b ≤ 0.355 then 0.20
  else if b ≤ 0.36 then 0.212
  else if b ≤ 0.42 then 0.218
  else if b ≤ 0.46 then 0.25
  else if b ≤ 0.495 then 0.265
  else if b ≤ 0.60 then 0.275
  else if b ≤ 0.70 then 0.25
  else if b ≤ 0.75 then 0.25
  else if b ≤ 0.90 then 0.20
  else 0.125

def W (b : ℝ) : ℝ :=
  if b ≤ 0.335 then 
    if b ≤ 0.20 then 0.30*b else 0.060+0.025*(b-0.20)/0.14
  else if b ≤ 0.355 then 0.105
  else if b ≤ 0.36 then 0.1105
  else if b ≤ 0.42 then 0.11775
  else if b ≤ 0.46 then 0.129
  else if b ≤ 0.495 then 0.131
  else if b ≤ 0.60 then 0.132-(2/21)*(b-0.495)
  else if b ≤ 0.70 then 0.122-0.11*(b-0.60)
  else if b ≤ 0.75 then 0.111-0.16*(b-0.70)
  else if b ≤ 0.90 then 0.105-(8/75)*(b-0.75)
  else 0.106-0.04*b

def bonus (_b : ℝ) : ℝ := 0.015

def cap (b r : ℝ) : ℝ :=
  if r = 0 then 1
  else if b ≤ 0.355 then 0.40
  else if b ≤ 0.42 then 0.45
  else if b ≤ 0.495 then 0.495
  else if b ≤ 0.60 then 0.60
  else if b ≤ 0.75 then 0.80
  else if b ≤ 0.90 then 0.90
  else 1

def target (β b r : ℝ) :=
  if r = 0 then price β b 0 0 (bonus b) else price β b r (W b) 0

theorem cap_bounds {b : ℝ} (r : ℝ) (hb : b ≤ 1) : b ≤ cap b r ∧ cap b r ≤ 1 := by
  unfold cap
  split_ifs <;> constructor <;> linarith

theorem T_bounds {b : ℝ} (hb : 0 ≤ b) : 0 ≤ T b ∧ T b ≤ 0.275 := by
  unfold T
  split_ifs <;> constructor <;> linarith

theorem T_pos {b : ℝ} (hb : 0 < b) : 0 < T b := by
  unfold T
  split_ifs <;> linarith

theorem W_nonneg {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : 0 ≤ W b := by
  unfold W
  split_ifs <;> norm_num <;> linarith

/-- A single segment of the mixed table. The endpoints agree in their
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

end Reservations.Exterior.MixedChart

