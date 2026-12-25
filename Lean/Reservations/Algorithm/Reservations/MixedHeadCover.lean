import Reservations.MixedHeadChart

/-!
# Interpolation covers all mixed child masses
Every row uses its printed cap and the indicated open-left,
closed-right interval. Both removal choices are treated explicitly.
-/
noncomputable section
namespace Reservations.Exterior.MixedChart
open PanelChart (Knot price)
set_option maxHeartbeats 6800000

private theorem knot (i : ℕ) (h : i < table.length := by decide) : table[i] ∈ table :=
  List.getElem_mem h

theorem unthinned {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Segment b 0 0 (bonus b) (cap b 0) := by
  simp only [cap,ite_true,bonus]
  exact flat (b₀ := 0) (b₁ := 1) (w₀ := 0) (w₁ := 0)
    (knot 0) (knot 2) (by norm_num) le_rfl le_rfl hb hb' (by ring)

theorem thinned_ramp {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 0.335) :
    Segment b (b/2) (W b) 0 0.40 := by
  have f₀ : (⟨0, (0:ℝ)/2, 0, 0.40, 0, true⟩ : Knot) ∈ table := by
    rw [zero_div]; exact knot 1
  have f₁ : (⟨0.20, (0.20:ℝ)/2, 0.06, 0.40, 0, true⟩ : Knot) ∈ table := by
    rw [show (0.20:ℝ)/2 = 0.10 by norm_num]; exact knot 3
  have f₂ : (⟨0.34, (0.34:ℝ)/2, 0.085, 0.40, 0, true⟩ : Knot) ∈ table := by
    rw [show (0.34:ℝ)/2 = 0.17 by norm_num]; exact knot 4
  unfold W
  rw [ite_eq_left hb']
  split
  · exact ramp f₀ f₁ (by norm_num) le_rfl hb (by assumption) (by ring)
  · exact ramp f₁ f₂ (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num; ring)

theorem thinned {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    Segment b (T b) (W b) 0 (cap b (T b)) := by
  have hr : T b ≠ 0 := (T_pos hb).ne'
  rw [cap,ite_eq_right hr]
  by_cases h0 : b ≤ 0.335
  · rw [T,ite_eq_left h0,ite_eq_left (by linarith : b ≤ 0.355)]
    exact thinned_ramp hb.le h0
  by_cases h1 : b ≤ 0.355
  · simp only [T,W,h0,h1,ite_true,ite_false]
    exact flat (b₀ := 0.335) (b₁ := 0.355) (w₀ := 0.105) (w₁ := 0.105)
      (knot 5) (knot 6) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h0) h1 (by ring)
  by_cases h2 : b ≤ 0.36
  · simp only [T,W,h0,h1,h2,(by linarith : b ≤ 0.42),ite_true,ite_false]
    exact flat (b₀ := 0.355) (b₁ := 0.36) (w₀ := 0.1105) (w₁ := 0.1105)
      (knot 7) (knot 8) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h1) h2 (by ring)
  by_cases h3 : b ≤ 0.42
  · simp only [T,W,h0,h1,h2,h3,ite_true,ite_false]
    exact flat (b₀ := 0.36) (b₁ := 0.42) (w₀ := 0.11775) (w₁ := 0.11775)
      (knot 9) (knot 10) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h2) h3 (by ring)
  by_cases h4 : b ≤ 0.46
  · simp only [T,W,h0,h1,h2,h3,h4,(by linarith : b ≤ 0.495),ite_true,ite_false]
    exact flat (b₀ := 0.42) (b₁ := 0.46) (w₀ := 0.129) (w₁ := 0.129)
      (knot 11) (knot 12) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h3) h4 (by ring)
  by_cases h5 : b ≤ 0.495
  · simp only [T,W,h0,h1,h2,h3,h4,h5,ite_true,ite_false]
    exact flat (b₀ := 0.46) (b₁ := 0.495) (w₀ := 0.131) (w₁ := 0.131)
      (knot 13) (knot 14) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h4) h5 (by ring)
  by_cases h6 : b ≤ 0.60
  · simp only [T,W,h0,h1,h2,h3,h4,h5,h6,ite_true,ite_false]
    exact flat (b₀ := 0.495) (b₁ := 0.60) (w₀ := 0.132) (w₁ := 0.122)
      (knot 15) (knot 16) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h5) h6 (by ring)
  by_cases h7 : b ≤ 0.70
  · simp only [T,W,h0,h1,h2,h3,h4,h5,h6,h7,(by linarith : b ≤ 0.75),ite_true,ite_false]
    exact flat (b₀ := 0.60) (b₁ := 0.70) (w₀ := 0.122) (w₁ := 0.111)
      (knot 17) (knot 18) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h6) h7 (by ring)
  by_cases h8 : b ≤ 0.75
  · simp only [T,W,h0,h1,h2,h3,h4,h5,h6,h7,h8,ite_true,ite_false]
    exact flat (b₀ := 0.70) (b₁ := 0.75) (w₀ := 0.111) (w₁ := 0.103)
      (knot 18) (knot 19) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h7) h8 (by ring)
  by_cases h9 : b ≤ 0.90
  · simp only [T,W,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,ite_true,ite_false]
    exact flat (b₀ := 0.75) (b₁ := 0.90) (w₀ := 0.105) (w₁ := 0.089)
      (knot 20) (knot 21) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h8) h9 (by ring)
  · simp only [T,W,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,ite_true,ite_false]
    exact flat (b₀ := 0.90) (b₁ := 1) (w₀ := 0.070) (w₁ := 0.066)
      (knot 22) (knot 23) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h9) hb' (by ring)

/-- A positive price at a reduced exit mean is enough for monotonicity in p. -/
theorem target_nonneg {β b r : ℝ} (hβ : β ≤ 0.69) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hr : r ≤ 1) : 0 ≤ target β b r := by
  have h₁ : 0 ≤ 1 - β*b := by nlinarith
  unfold target price
  split
  · have hg : 0 ≤ bonus b := by norm_num [bonus]
    nlinarith [mul_nonneg hg hb]
  · rw [sub_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) h₁) (W_nonneg hb hb')

/-- Every admissible endpoint of a child is covered by a listed segment. -/
theorem table_cover {b r : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hr : r = 0 ∨ r = T b) :
    ∃ w g : ℝ, Segment b r w g (cap b r) ∧ ∀ β, target β b r = price β b r w g := by
  by_cases hz : r = 0
  · subst r
    exact ⟨0, bonus b, unthinned hb hb', fun β => by simp [target]⟩
  have h := hr.resolve_left hz
  have hp : 0 < b := hb.lt_of_ne (by
    intro h0
    apply hz
    rw [h, ← h0]
    norm_num [T])
  exact ⟨W b, 0, by rw [h]; exact thinned hp hb', fun β => by simp [target, hz]⟩

def rawPayment (β b r : ℝ) :=
  let ψ := 0.999999 - β*b
  let S := ψ + W b / (1 - T b)
  let L := ψ + (bonus b*b - W b) / T b
  (S + 1 / 1000000) * (1 - r) - (S - L) * max 0 (T b - r)

/-- At both admissible choices, the tariff pays exactly the price used
in the interpolation theorem, including the case of a zero-mass child. -/
theorem rawPayment_eq {β b r : ℝ} (hb : 0 ≤ b) (hr : r = 0 ∨ r = T b) :
    rawPayment β b r = target β b r := by
  have ht := T_bounds hb
  have ht1 : 0 < 1 - T b := by linarith
  by_cases h : r = 0
  · subst r
    rcases hb.eq_or_lt with h0|h0
    · rw [← h0]
      norm_num [rawPayment, T, W, target, bonus, price]
    have ht0 := T_pos h0
    simp only [rawPayment, sub_zero, max_eq_right ht.1, target, ite_true, price]
    field_simp
    ring
  · rw [target, ite_eq_right h, hr.resolve_left h]
    simp only [rawPayment, sub_self, max_self, mul_zero, sub_zero, price]
    field_simp
    ring

end Reservations.Exterior.MixedChart
