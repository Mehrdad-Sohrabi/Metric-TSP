import Reservations.EndpointChart

/-!
# Exhaustive interval coverage for the nonmixed table

The unthinned row uses the extra 0.021 bonus and the smaller cap exactly
when 0.275 < b ≤ 0.40. The thinned ramp stops at 0.275 even though its
second interpolation endpoint is at 0.34.
-/
noncomputable section
namespace Reservations.Exterior.PanelChart
set_option maxHeartbeats 4200000

private theorem knot (i : ℕ) (h : i < table.length := by decide) : table[i] ∈ table :=
  List.getElem_mem h

/-- The zero-removal choice uses either the ordinary or the bonus interval. -/
theorem unthinned {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Segment b 0 0 (bonus b) (cap b 0) := by
  by_cases small : b ≤ 0.275
  · simp only [bonus, cap, small, ite_true]
    exact flat (b₀ := 0) (b₁ := 1) (w₀ := 0) (w₁ := 0)
      (knot 0) (knot 2) (by norm_num) le_rfl le_rfl hb hb' (by ring)
  by_cases middle : b ≤ 0.40
  · simp only [bonus, cap, small, middle, ite_true, ite_false]
    exact flat (b₀ := 0.275) (b₁ := 0.40) (w₀ := 0) (w₁ := 0)
      (knot 3) (knot 4) (by norm_num) (by norm_num) le_rfl
      (le_of_not_ge small) middle (by ring)
  · simp only [bonus, cap, small, middle, ite_true, ite_false]
    exact flat (b₀ := 0) (b₁ := 1) (w₀ := 0) (w₁ := 0)
      (knot 0) (knot 2) (by norm_num) le_rfl le_rfl hb hb' (by ring)

/-- The two ramp pieces. -/
theorem thinned_ramp {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 0.275) :
    Segment b (b/2) (W b) 0 0.40 := by
  have f₀ : (⟨0, (0:ℝ)/2, 0, 0.40, 0, true⟩ : Knot) ∈ table := by
    rw [zero_div]; exact knot 1
  have f₁ : (⟨0.20, (0.20:ℝ)/2, 0.06, 0.40, 0, true⟩ : Knot) ∈ table := by
    rw [show (0.20:ℝ)/2 = 0.10 by norm_num]; exact knot 5
  have f₂ : (⟨0.34, (0.34:ℝ)/2, 0.085, 0.40, 0, true⟩ : Knot) ∈ table := by
    rw [show (0.34:ℝ)/2 = 0.17 by norm_num]; exact knot 6
  unfold W
  rw [ite_eq_left hb']
  split
  · exact ramp f₀ f₁ (by norm_num) le_rfl hb (by assumption) (by ring)
  · exact ramp f₁ f₂ (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num; ring)

/-- The endpoint intervals in the right half of the table in Section 5.4. -/
theorem thinned {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    Segment b (T b) (W b) 0 (cap b (T b)) := by
  have hr : T b ≠ 0 := (T_pos hb).ne'
  rw [cap, ite_eq_right hr]
  by_cases h₀ : b ≤ 0.275
  · rw [T,ite_eq_left h₀, ite_eq_left (by linarith : b ≤ 0.40)]
    exact thinned_ramp hb.le h₀
  by_cases h₁ : b ≤ 0.30
  · simp only [T, W, h₀, h₁, (by linarith : b ≤ 0.40), ite_true, ite_false]
    exact flat (b₀ := 0.275) (b₁ := 0.30) (w₀ := 0.098) (w₁ := 0.098)
      (knot 7) (knot 8) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₀) h₁ (by ring)
  by_cases h₂ : b ≤ 0.33
  · simp only [T, W, h₀, h₁, h₂, (by linarith : b ≤ 0.40), ite_true, ite_false]
    exact flat (b₀ := 0.30) (b₁ := 0.33) (w₀ := 0.105) (w₁ := 0.105)
      (knot 9) (knot 10) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₁) h₂ (by ring)
  by_cases h₃ : b ≤ 0.355
  · simp only [T, W, h₀, h₁, h₂, h₃, (by linarith : b ≤ 0.40), (by linarith : b ≤ 0.90), ite_true, ite_false]
    exact flat (b₀ := 0.33) (b₁ := 0.355) (w₀ := 0.1215) (w₁ := 0.1215)
      (knot 11) (knot 12) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₂) h₃ (by ring)
  by_cases h₄ : b ≤ 0.40
  · simp only [T, W, h₀, h₁, h₂, h₃, h₄, (by linarith : b ≤ 0.90), ite_true, ite_false]
    exact flat (b₀ := 0.355) (b₁ := 0.40) (w₀ := 0.124) (w₁ := 0.124)
      (knot 13) (knot 14) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₃) h₄ (by ring)
  by_cases h₅ : b ≤ 0.50
  · simp only [T, W, h₀, h₁, h₂, h₃, h₄, h₅, (by linarith : b ≤ 0.90), ite_true, ite_false]
    exact flat (b₀ := 0.40) (b₁ := 0.50) (w₀ := 0.09725) (w₁ := 0.092)
      (knot 15) (knot 16) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₄) h₅ (by ring)
  by_cases h₆ : b ≤ 0.60
  · simp only [T, W, h₀, h₁, h₂, h₃, h₄, h₅, h₆, (by linarith : b ≤ 0.90), ite_true, ite_false]
    exact flat (b₀ := 0.50) (b₁ := 0.60) (w₀ := 0.092) (w₁ := 0.0795)
      (knot 17) (knot 18) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₅) h₆ (by ring)
  by_cases h₇ : b ≤ 0.90
  · simp only [T, W, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ite_true, ite_false]
    exact flat (b₀ := 0.60) (b₁ := 0.90) (w₀ := 0.0795) (w₁ := 0.0395)
      (knot 19) (knot 20) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₆) h₇ (by norm_num; ring)
  · simp only [T, W, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ite_false]
    exact flat (b₀ := 0.90) (b₁ := 1) (w₀ := 0.045) (w₁ := 0.035)
      (knot 21) (knot 22) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge h₇) hb' (by ring)

/-- A positive price at a reduced exit mean is enough for monotonicity in p. -/
theorem target_nonneg {β b r : ℝ} (hβ : β ≤ 0.69) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hr : r ≤ 1) : 0 ≤ target β b r := by
  have h₁ : 0 ≤ 1 - β*b := by nlinarith
  unfold target price
  split
  · have hg : 0 ≤ bonus b := by unfold bonus; split_ifs <;> norm_num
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

end Reservations.Exterior.PanelChart
