import Reservations.RoutePremium

/-! # Two ways to draw on the premium of an adjacency -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

open Grid Paths.Search
theorem rho_pos : 0 < (Column.rho : ℝ) := by norm_num [Column.rho]

theorem scalar_funded {p r z m : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hz : (Column.h:ℝ) ≤ z)
    (h : p*z ≤ m) (hh : (r+2.573*(p-r))*z ≤ m) :
    p ≤ m + r*(1-min 1 z) := by
  have z0 : 1 ≤ 2.573*z := by
    norm_num [Column.h,Column.fH,Column.theta] at hz
    linarith only [hz]
  rcases le_total p r with le|le
  · rcases le_total 1 z with h1|h1
    · rw [min_eq_left h1]
      linarith only [h,mul_le_mul_of_nonneg_left h1 hp]
    rw [min_eq_right h1]
    linarith only [h,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h1)]
  have h' := mul_le_mul_of_nonneg_left z0 (sub_nonneg.mpr le)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) z) hr
  linarith only [hh,h',h2]

theorem fund_linear {p : ℝ} {E : Labels n}
    (hs : E ⊆ owners R) (he : ∀ e ∈ E, p ≤ c e - R.price + L.tax e) :
    p*(∑ e ∈ E, x e) ≤ ∑ e ∈ E, L.funds e := by
  rw [mul_sum]
  exact sum_le_sum fun e h => mul_le_mul_of_nonneg_right
    ((he e h).trans (L.left_payment (hs h))) (hx.1 e)

theorem fund_full {p : ℝ} {E : Labels n}
    (hs : E ⊆ owners R) (he : ∀ e ∈ E, p ≤ c e - R.price + L.tax e)
    (hp : 0 ≤ p) (hz : (Column.h:ℝ) ≤ ∑ e ∈ E, x e) :
    p ≤ (∑ e ∈ E, L.funds e) + (Column.rho:ℝ)*R.price*(1-min 1 (∑ e ∈ E, x e)) := by
  have hr := mul_nonneg rho_pos.le (show 0 ≤ R.price from (d.positive _).le)
  refine scalar_funded hr hp hz (L.fund_linear hs he) ?_
  rw [mul_sum]
  refine sum_le_sum fun e h => mul_le_mul_of_nonneg_right (le_trans ?_ (L.upper_payment (hs h))) (hx.1 e)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (he e h) le_rfl) (by norm_num))

theorem fund_weak {p a : ℝ} {E : Labels n}
    (hs : E ⊆ owners R) (he : ∀ e ∈ E, p ≤ c e - R.price + L.tax e)
    (h : p ≤ a) (hz : (∑ e ∈ E, x e) ≤ 1) :
    p ≤ (∑ e ∈ E, L.funds e) + a*(1-(∑ e ∈ E, x e)) := by
  linarith only [L.fund_linear hs he,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz)]

end Schedules

end Reservations.Bands
