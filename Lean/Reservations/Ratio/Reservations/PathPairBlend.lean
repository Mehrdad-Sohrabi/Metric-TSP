import Reservations.PathOriginalCost

/-!
# Section 6.3, mixing the tracked and cheapest mate prices

Here p is the available price per label, r the cheapest mate cost,
s the regional unit price and M the interval ceiling. No division by
the adjacency mass occurs, including when that mass is zero.
-/
noncomputable section
namespace Reservations.Paths.Pairs
open TSPGap Finset Classical Search
set_option maxHeartbeats 1700000

theorem small_h : threshold ≤ 1 := threshold_gap.trans (sub_le_self _ eta_nn)

theorem price_split {s M r c a t y b p : ℝ}
    (h : p = c-s + (1/threshold-1)*max 0 (c-M) + (1/threshold)*a)
    (ha : 0 ≤ a) (hc : r ≤ c) (hu : r ≤ M)
    (ht : t ≤ a) (hy : y ≤ c+t-b) :
    r-s ≤ p ∧ y-M+b ≤ threshold*(p-(r-s)) := by
  have hp := threshold_pos
  constructor
  · rw [h]
    exact (sub_le_sub hc le_rfl).trans (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg le_rfl (mul_nonneg (sub_nonneg.mpr
      ((one_le_div hp).mpr small_h)) (le_max_left _ _)))
      (mul_nonneg (one_div_nonneg.mpr hp.le) ha))
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (c-M)) (sub_nonneg.mpr small_h)
  have he : threshold*(p-(r-s)) =
      threshold*(c-r) + (1-threshold)*max 0 (c-M) + a := by
    rw [h]
    field_simp
    ring
  rw [he]
  linarith only [hy,ht,h₁,h₂]

theorem mix {X M y b r P : ℝ} (hy : y ≤ M)
    (h₀ : X*r ≤ P) (h₁ : X*(y-M+b) ≤ threshold*(P-X*r)) :
    y + min 1 (X/threshold)*b + X*r ≤ M+P := by
  apply le_of_mul_le_mul_left _ threshold_pos
  rcases le_total X threshold with h|h
  · have he : threshold * (X/threshold) = X := mul_div_cancel₀ _ threshold_pos.ne'
    rw [min_eq_right ((div_le_one threshold_pos).mpr h)]
    have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hy) (sub_nonneg.mpr h)
    linarith only [h₁,hh,congrArg (fun z : ℝ => z*b) he]
  rw [min_eq_left ((one_le_div threshold_pos).mpr h)]
  rcases le_total 0 (y-M+b) with hs|hs
  · linarith only [h₁,mul_le_mul_of_nonneg_right h hs]
  linarith only [mul_le_mul_of_nonneg_left h₀ threshold_pos.le,
    mul_le_mul_of_nonneg_left hs threshold_pos.le]

theorem rebate_le {X s : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ X) :
    min 1 (X/threshold)*((Column.B:ℝ)*s) ≤ X*s := by
  have hb : (Column.B:ℝ) ≤ threshold := by
    exact_mod_cast (by decide +kernel : Column.B ≤ Column.h)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (min_le_right _ _) hb
    Global.b_pos.le (div_nonneg hx threshold_pos.le)).trans_eq
    (div_mul_cancel₀ _ threshold_pos.ne')) hs

end Reservations.Paths.Pairs
