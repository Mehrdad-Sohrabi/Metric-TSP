import Reservations.HitMatrix

/-!
# The charges `d₃, d₄` decrease in the mean (Draft lines 1390–1392; d₃, d₄ at 1272, 1293)

"For each rectangle in `(d, w)` take `d₃, d₄` at its least `M` minus `0.01`, floored at zero and
rounded further down to a tabulated value. Both coefficients decrease weakly."

* `three_anti`, `d3_anti`: `three M a = 3 − (min(M, 1.75) − a)₊` and
  `d₃ = R/2 + (1 − 3R)·three/18` decrease in `M` (`R ≤ 1/3`).
* `four_anti`, `unspent_mono`, `price4_anti`, `d4_anti`: `D = 4 − (min(M, 2.60) − 2)₊` decreases,
  `u = (min(M, 2) − 1 − a)₊` increases, so `(D − u)²/(16 D)` and `d₄ = c + (1 − 4c)·(D − u)²/(16D)`
  decrease (`a ≥ 0`, `c ≤ 1/4`).
* `charge_anti`: every charge `Single.charge r R c M a n` at a mean `M' ≥ M` is at most the charge
  at `M`: the tables of the certificate, taken at a tabulated floor `≤ M`, bound the charges.
-/

namespace Reservations.Exterior.ChargeMono
open Single

theorem three_anti {M M' a : ℝ} (h : M ≤ M') : three M' a ≤ three M a := by
  unfold three
  have : min M 1.75 ≤ min M' 1.75 := min_le_min_right _ h
  have : max 0 (min M 1.75 - a) ≤ max 0 (min M' 1.75 - a) := max_le_max (le_refl _) (by linarith)
  linarith

theorem d3_anti {R M M' a : ℝ} (hR : R ≤ 1/3) (h : M ≤ M') : d3 R M' a ≤ d3 R M a := by
  unfold d3
  have h3 := three_anti (a := a) h
  have : 0 ≤ 1 - 3 * R := by linarith
  have := mul_le_mul_of_nonneg_left h3 this
  linarith

theorem four_anti {M M' : ℝ} (h : M ≤ M') : four M' ≤ four M := by
  unfold four
  have : min M 2.60 ≤ min M' 2.60 := min_le_min_right _ h
  have : max 0 (min M 2.60 - 2) ≤ max 0 (min M' 2.60 - 2) := max_le_max (le_refl _) (by linarith)
  linarith

theorem four_ge (M : ℝ) : 3.4 ≤ four M := by
  unfold four
  have : max 0 (min M 2.60 - 2) ≤ 0.6 :=
    max_le (by norm_num) (by have := min_le_right M (2.60:ℝ); linarith)
  linarith

theorem four_le (M : ℝ) : four M ≤ 4 := by
  unfold four; have := le_max_left 0 (min M 2.60 - 2); linarith

theorem unspent_mono {M M' a : ℝ} (h : M ≤ M') : unspent M a ≤ unspent M' a := by
  unfold unspent
  have : min M 2 ≤ min M' 2 := min_le_min_right _ h
  exact max_le_max (le_refl _) (by linarith)

theorem unspent_nonneg (M a : ℝ) : 0 ≤ unspent M a := le_max_left _ _

theorem unspent_le {M a : ℝ} (ha : 0 ≤ a) : unspent M a ≤ 1 := by
  unfold unspent
  exact max_le (by norm_num) (by have := min_le_right M (2:ℝ); linarith)

/-- `(D − u)²/(16 D)` decreases when `D` decreases and `u` increases (`0 ≤ u ≤ 1`, `D ≥ 3`). -/
theorem quot_anti {D D' u u' : ℝ} (hD' : 3 ≤ D') (hDD : D' ≤ D) (hu : 0 ≤ u) (huu : u ≤ u')
    (hu' : u' ≤ 1) : (D' - u') ^ 2 / (16 * D') ≤ (D - u) ^ 2 / (16 * D) := by
  have hD'p : 0 < 16 * D' := by linarith
  have hDp : 0 < 16 * D := by linarith
  rw [div_le_div_iff₀ hD'p hDp]
  have h1 : (D' - u') ^ 2 ≤ (D' - u) ^ 2 := by nlinarith
  have h2 : (D' - u) ^ 2 * D ≤ (D - u) ^ 2 * D' := by
    have : (D - u) ^ 2 * D' - (D' - u) ^ 2 * D = (D - D') * (D * D' - u ^ 2) := by ring
    have : 0 ≤ (D - D') * (D * D' - u ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  nlinarith

theorem price4_anti {M M' a : ℝ} (ha : 0 ≤ a) (h : M ≤ M') : price4 M' a ≤ price4 M a := by
  unfold price4
  exact quot_anti (le_trans (by norm_num) (four_ge M')) (four_anti h) (unspent_nonneg M a)
    (unspent_mono h) (unspent_le ha)

theorem d4_anti {c M M' a : ℝ} (hc : c ≤ 1/4) (ha : 0 ≤ a) (h : M ≤ M') :
    d4 c M' a ≤ d4 c M a := by
  unfold d4
  have hp := price4_anti ha h
  have : 0 ≤ 1 - 4 * c := by linarith
  have := mul_le_mul_of_nonneg_left hp this
  linarith

/-- **Charges decrease in the mean.** -/
theorem charge_anti {r R c M M' a : ℝ} (hR : R ≤ 1/3) (hc : c ≤ 1/4) (ha : 0 ≤ a) (h : M ≤ M')
    (n : ℕ) : charge r R c M' a n ≤ charge r R c M a n := by
  unfold charge
  split_ifs
  · exact d3_anti hR h
  · exact d4_anti hc ha h
  · exact le_refl _

end Reservations.Exterior.ChargeMono
