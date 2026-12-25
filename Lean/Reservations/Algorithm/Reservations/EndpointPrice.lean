import Reservations.EndpointCover

/-!
# The scalar child price and the ordered law domain

The reserve of one part per million cancels at both removal choices.
The dense part of the proof only calls the matrix test when the mean M
exceeds 0.8, so the small-mean branch M ≤ 0.20 is unnecessary here.
-/
noncomputable section
namespace Reservations.Exterior.PanelChart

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

/-- An ordered shifted binomial rest law and the three distinguished trials.
The inequalities constrain only scalars. Neither n nor a graph appears. -/
structure LawData where
  d : ℝ
  q₂ : ℝ
  q₃ : ℝ
  k : ℕ
  m : ℕ
  y : ℝ
  M : ℝ
  hd : 0 ≤ d ∧ d ≤ 1
  h₃ : 0 ≤ q₃
  h₃₂ : q₃ ≤ q₂
  h₂₁ : q₂ ≤ 1 - d
  hy : 0 ≤ y ∧ y ≤ 1
  heq : M = (1 - d) + q₂ + q₃ + (k + m*y)
  dense : 0.8 < M
  bound : 1 + M - (1-d) ≤ 4

namespace LawData

theorem q₂_bounds (q : LawData) : 0 ≤ q.q₂ ∧ q.q₂ ≤ 1 :=
  ⟨q.h₃.trans q.h₃₂, q.h₂₁.trans (sub_le_self _ q.hd.1)⟩

theorem q₃_bounds (q : LawData) : 0 ≤ q.q₃ ∧ q.q₃ ≤ 1 :=
  ⟨q.h₃, q.h₃₂.trans q.q₂_bounds.2⟩

theorem M_nonneg (q : LawData) : 0 ≤ q.M := (by norm_num : (0:ℝ) ≤ 0.8).trans q.dense.le

/-- The grid only needs k = 0, 1, 2, 3 and 0 ≤ s ≤ min 3 m. -/
theorem box (q : LawData) :
    0 ≤ q.m*q.y ∧ q.m*q.y ≤ min (3:ℝ) q.m ∧ q.k ≤ 3 ∧
    q.q₂ + q.q₃ + q.k + q.m*q.y ≤ 3 := by
  have hk : (0:ℝ) ≤ q.k := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ q.m := Nat.cast_nonneg _
  have hs := mul_nonneg hm q.hy.1
  have h : q.q₂ + q.q₃ + q.k + q.m*q.y ≤ 3 := by
    linarith only [q.heq, q.bound]
  refine ⟨hs, le_min ?_ ?_, ?_, h⟩
  · linarith only [h, q.q₂_bounds.1, q.h₃, hk]
  · exact (mul_le_of_le_one_right hm q.hy.2)
  · have hk3 : (q.k:ℝ) ≤ 3 := by linarith only [h, q.q₂_bounds.1, q.h₃, hs]
    exact_mod_cast hk3

end LawData

end Reservations.Exterior.PanelChart
