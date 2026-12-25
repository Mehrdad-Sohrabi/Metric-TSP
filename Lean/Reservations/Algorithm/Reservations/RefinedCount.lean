import Reservations.MatrixLaw
import Reservations.EightCoord
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A sharper count bound for the eight-coordinate test (item 2)

`MatrixLaw.law_test` bounds the pair part of one outcome by the constant `λ(N)` (`1/2, 1/3, 1/4,
1/4, 1/4, 5/36`). Here the bound uses the outcome's actual charges `c_N, c_{N+1}, c_{N+2}` and the
successful diagonal deduction (Cauchy–Schwarz on the `N` successful coordinates):

`uᵀ C(o) u ≤ c_N (x² − x²/N) + 2 c_{N+1} x y + c_{N+2} y²`,
with `x, y` the successful and unsuccessful weights (`quad_refined`, `chg_refined`).

* `qC_le_refined`: `qC ≤ (Σ_o pr(o) λ̂(N(o))) (Σ z)²` for any `λ̂` dominating the two-variable form
  at each count `N ≤ 4` (a one-dimensional quadratic bound) and `5/36` at `N ≥ 5`.
* `law_test_refined`: the matrix test from the scalar condition `p M (b X + Y) ≤ A` with
  `X = Σ_o pr(o) λ̂(N(o))`.

Numerically (nonmixed tables, binomial laws, `p₀`): `law_test` leaves ≈ 17% (`r = 0`) and ≈ 15%
(`r = T`) of sampled points; with the exact per-count maximum as `λ̂` the remainder is ≈ 0.5% and
≈ 2% (scratchG3/resid.py).
-/

noncomputable section
namespace Reservations.Exterior.RefinedCount
open Finset
open MatrixLaw (Out cnt succ chg qC qf pr Elen lenLaw pr_nonneg qf_split Elen_le succ_le_one
  succ_seven sum_succ)
open MatrixCorner (u u_nonneg u_sum)

/-- One outcome, abstract form: success indicators `Z` (`Z 7 = 0`), `Σ Z = N`, charges `ch`. -/
theorem quad_refined (Z : Fin 8 → ℕ) (hZ : ∀ j, Z j ≤ 1) (h7 : Z 7 = 0) {N : ℕ}
    (hN : ∑ j, Z j = N) (ch : ℕ → ℝ) (hc0 : 0 ≤ ch N) (hc2 : 0 ≤ ch (N + 2))
    (w : Fin 8 → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ j, ∑ k, w j * (if j ≠ k ∨ j = 7 then ch (2 + N - Z j - Z k) else 0) * w k ≤
      ch N * ((∑ j, w j * Z j)^2 - (∑ j, w j * Z j)^2 / N) +
        2 * ch (N + 1) * (∑ j, w j * Z j) * (∑ j, w j * (1 - (Z j : ℝ))) +
        ch (N + 2) * (∑ j, w j * (1 - (Z j : ℝ)))^2 := by
  set zr : Fin 8 → ℝ := fun j => (Z j : ℝ) with hzr
  have hz01 : ∀ j, zr j = 0 ∨ zr j = 1 := fun j => by
    have := hZ j
    interval_cases h : Z j <;> simp [hzr, h]
  set W : Fin 8 → Fin 8 → ℝ := fun j k => ch N * zr j * zr k +
    ch (N + 1) * (zr j * (1 - zr k) + (1 - zr j) * zr k) + ch (N + 2) * (1 - zr j) * (1 - zr k)
    with hWdef
  have hW : ∀ j k, ch (2 + N - Z j - Z k) = W j k := by
    intro j k
    have hj := hZ j
    have hk := hZ k
    simp only [hWdef, hzr]
    interval_cases hzj : Z j <;> interval_cases hzk : Z k
    · rw [show 2 + N - 0 - 0 = N + 2 by omega]; push_cast; ring
    · rw [show 2 + N - 0 - 1 = N + 1 by omega]; push_cast; ring
    · rw [show 2 + N - 1 - 0 = N + 1 by omega]; push_cast; ring
    · rw [show 2 + N - 1 - 1 = N by omega]; push_cast; ring
  have hsplit : ∀ j k, w j * (if j ≠ k ∨ j = 7 then ch (2 + N - Z j - Z k) else 0) * w k =
      w j * W j k * w k - (if j = k ∧ j ≠ 7 then w j * W j k * w k else 0) := by
    intro j k
    rw [hW]
    by_cases h : j ≠ k ∨ j = 7
    · rw [if_pos h, if_neg (by tauto)]; ring
    · rw [if_neg h, if_pos (by tauto)]; ring
  simp only [hsplit, sum_sub_distrib]
  set x := ∑ j, w j * zr j with hx
  set y := ∑ j, w j * (1 - zr j) with hy
  have hfull : ∑ j, ∑ k, w j * W j k * w k =
      ch N * (x * x) + ch (N + 1) * (x * y + y * x) + ch (N + 2) * (y * y) := by
    rw [hx, hy]
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hWdef]; ring
  -- the diagonal deduction
  have hdiag : ch N * ∑ j, w j ^ 2 * zr j ≤
      ∑ j, ∑ k, (if j = k ∧ j ≠ 7 then w j * W j k * w k else 0) := by
    have e : ∀ j, (∑ k, (if j = k ∧ j ≠ 7 then w j * W j k * w k else 0)) =
        if j ≠ 7 then w j * W j j * w j else 0 := by
      intro j
      by_cases h7' : j = 7
      · subst h7'; simp
      · rw [if_pos h7', sum_eq_single j]
        · rw [if_pos ⟨rfl, h7'⟩]
        · intro k _ hk; rw [if_neg (by tauto)]
        · intro h; exact absurd (mem_univ j) h
    simp only [e]
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases h7' : j = 7
    · subst h7'
      have : zr 7 = 0 := by simp [hzr, h7]
      rw [if_neg (not_not.mpr rfl), this]; simp
    · rw [if_pos h7']
      simp only [hWdef]
      rcases hz01 j with h | h <;> rw [h] <;> nlinarith [sq_nonneg (w j), hc2]
  -- Cauchy–Schwarz on the successful coordinates
  have hCS : x ^ 2 / N ≤ ∑ j, w j ^ 2 * zr j := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0, Nat.cast_zero, div_zero]
      exact sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (by rcases hz01 j with h | h <;> rw [h] <;> norm_num)
    · set S := univ.filter (fun j => Z j = 1) with hS
      have hxS : x = ∑ j ∈ S, w j := by
        rw [hx, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        rcases hz01 j with h | h
        · have : Z j ≠ 1 := by intro e; simp [hzr, e] at h
          rw [if_neg this, h, mul_zero]
        · have : Z j = 1 := by have := h; simp only [hzr] at this; exact_mod_cast this
          rw [if_pos this, h, mul_one]
      have hqS : ∑ j, w j ^ 2 * zr j = ∑ j ∈ S, w j ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        rcases hz01 j with h | h
        · have : Z j ≠ 1 := by intro e; simp [hzr, e] at h
          rw [if_neg this, h, mul_zero]
        · have : Z j = 1 := by have := h; simp only [hzr] at this; exact_mod_cast this
          rw [if_pos this, h, mul_one]
      have hcard : (S.card : ℝ) = N := by
        rw [← hN, hS, card_filter]
        push_cast
        refine sum_congr rfl fun j _ => ?_
        have := hZ j
        interval_cases h : Z j <;> simp [h]
      have hcs := sum_mul_sq_le_sq_mul_sq S w (fun _ => (1:ℝ))
      simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
      rw [hcard, ← hxS] at hcs
      have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
      rw [div_le_iff₀ hNr, hqS]
      linarith
  rw [hfull]
  have := mul_le_mul_of_nonneg_left hCS hc0
  nlinarith [this, hdiag]

/-- One outcome of the eight-coordinate model, with a bound `λ̂` on the two-variable form. -/
theorem chg_refined {r R c M a : ℝ} (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a)
    (hr : 0 ≤ r ∧ r ≤ 1) (lam : ℕ → ℝ)
    (hlam : ∀ N ≤ 4, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Single.charge r R c M a N * (x ^ 2 - x ^ 2 / N) + 2 * Single.charge r R c M a (N + 1) * x * y +
        Single.charge r R c M a (N + 2) * y ^ 2 ≤ lam N * (x + y) ^ 2)
    (hlam5 : ∀ N, 5 ≤ N → 5/36 ≤ lam N) (o : Out) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    ∑ j, ∑ k, u z j * chg r R c M a o j k * u z k ≤ lam (cnt o) * (∑ j, z j) ^ 2 := by
  have hu := u_nonneg hz
  by_cases h5 : 5 ≤ cnt o
  · have e : ∀ j k, u z j * chg r R c M a o j k * u z k = 5/36 * (u z j * u z k) := by
      intro j k; unfold chg; rw [if_pos h5]; ring
    simp only [e]
    calc ∑ j, ∑ k, 5/36 * (u z j * u z k) = 5/36 * ((∑ j, u z j) * (∑ k, u z k)) := by
          rw [sum_mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by rw [mul_sum]
      _ = 5/36 * (∑ j, z j) ^ 2 := by rw [u_sum, sq]
      _ ≤ lam (cnt o) * (∑ j, z j) ^ 2 := mul_le_mul_of_nonneg_right (hlam5 _ h5) (sq_nonneg _)
  · have h4 : cnt o ≤ 4 := by omega
    have e : ∀ j k, chg r R c M a o j k =
        if j ≠ k ∨ j = 7 then Single.charge r R c M a (2 + cnt o - succ o j - succ o k) else 0 := by
      intro j k; unfold chg; rw [if_neg h5]
    simp only [e]
    have hq := quad_refined (succ o) (succ_le_one o) (succ_seven o) (sum_succ o h4)
      (Single.charge r R c M a) (EightCoord.charge_nonneg hr hR hc ha _)
      (EightCoord.charge_nonneg hr hR hc ha _) (u z) hu
    have hx0 : 0 ≤ ∑ j, u z j * (succ o j : ℝ) :=
      sum_nonneg fun j _ => mul_nonneg (hu j) (Nat.cast_nonneg _)
    have hy0 : 0 ≤ ∑ j, u z j * (1 - (succ o j : ℝ)) :=
      sum_nonneg fun j _ => mul_nonneg (hu j) (by
        have := succ_le_one o j
        have : ((succ o j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
        linarith)
    have hxy : (∑ j, u z j * (succ o j : ℝ)) + ∑ j, u z j * (1 - (succ o j : ℝ)) = ∑ j, z j := by
      rw [← sum_add_distrib, ← u_sum z]
      exact sum_congr rfl fun j _ => by ring
    have hl := hlam (cnt o) h4 _ _ hx0 hy0
    rw [hxy] at hl
    have e2 : 2 * Single.charge r R c M a (cnt o + 1) * (∑ j, u z j * (succ o j : ℝ)) *
        (∑ j, u z j * (1 - (succ o j : ℝ))) =
        2 * Single.charge r R c M a (cnt o + 1) * (∑ j, u z j * (succ o j : ℝ)) *
        (∑ j, u z j * (1 - (succ o j : ℝ))) := rfl
    linarith

/-- The refined count bound for the expected pair part. -/
theorem qC_le_refined {d q2 q3 r R c M a : ℝ} {py : Fin 6 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a) (hr : 0 ≤ r ∧ r ≤ 1)
    (lam : ℕ → ℝ)
    (hlam : ∀ N ≤ 4, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Single.charge r R c M a N * (x ^ 2 - x ^ 2 / N) + 2 * Single.charge r R c M a (N + 1) * x * y +
        Single.charge r R c M a (N + 2) * y ^ 2 ≤ lam N * (x + y) ^ 2)
    (hlam5 : ∀ N, 5 ≤ N → 5/36 ≤ lam N) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    qC d q2 q3 py r R c M a z ≤ (∑ o, pr d q2 q3 py o * lam (cnt o)) * (∑ j, z j) ^ 2 := by
  unfold qC
  rw [sum_mul]
  refine sum_le_sum fun o _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (chg_refined hR hc ha hr lam hlam hlam5 o hz)
    (pr_nonneg hd h2 h3 hpy o)

/-- The matrix test from the scalar condition with the refined count bound. -/
theorem law_test_refined {d q2 q3 b r R c M a p A Y : ℝ} {py : Fin 6 → ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y)
    (hb : 0 ≤ b) (hr : 0 ≤ r ∧ r ≤ 1) (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4)
    (ha : 0 ≤ a) (hpM : 0 ≤ p * M) (lam : ℕ → ℝ)
    (hlam : ∀ N ≤ 4, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Single.charge r R c M a N * (x ^ 2 - x ^ 2 / N) + 2 * Single.charge r R c M a (N + 1) * x * y +
        Single.charge r R c M a (N + 2) * y ^ 2 ≤ lam N * (x + y) ^ 2)
    (hlam5 : ∀ N, 5 ≤ N → 5/36 ≤ lam N)
    (hY : lenLaw d q2 q3 py r ≤ Y ∨ ∀ j, Elen d q2 q3 py r j ≤ Y)
    (cond : p * M * (b * (∑ o, pr d q2 q3 py o * lam (cnt o)) + Y) ≤ A) {z : Fin 8 → ℝ}
    (hz : ∀ j, 0 ≤ z j) :
    0 ≤ A * (∑ j, z j)^2 - p * M * qf d q2 q3 py b r R c M a z := by
  set X := ∑ o, pr d q2 q3 py o * lam (cnt o)
  have hT2 : 0 ≤ (∑ j, z j)^2 := sq_nonneg _
  have hT : 0 ≤ ∑ j, z j := sum_nonneg fun j _ => hz j
  have hC : qC d q2 q3 py r R c M a z ≤ X * (∑ j, z j)^2 :=
    qC_le_refined hd h2 h3 hpy hR hc ha hr lam hlam hlam5 hz
  have hY' : ∀ j, Elen d q2 q3 py r j ≤ Y := by
    rcases hY with hY | hY
    · exact fun j => (Elen_le hd h2 h3 hpy hr j).trans hY
    · exact hY
  have hL : (∑ j, z j) * ∑ j, u z j * Elen d q2 q3 py r j ≤ Y * (∑ j, z j)^2 := by
    have : ∑ j, u z j * Elen d q2 q3 py r j ≤ ∑ j, u z j * Y :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY' j) (u_nonneg hz j)
    rw [← sum_mul, u_sum z] at this
    nlinarith
  rw [qf_split]
  have hq : b * qC d q2 q3 py r R c M a z + (∑ j, z j) * ∑ j, u z j * Elen d q2 q3 py r j ≤
      (b * X + Y) * (∑ j, z j)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hC hb]
  nlinarith [mul_le_mul_of_nonneg_left hq hpM, mul_le_mul_of_nonneg_right cond hT2]

/-- Copositivity of a `2 × 2` form on the quadrant: the scalar check that discharges `hlam`. -/
theorem two_cop {α β γ L : ℝ} (hα : α ≤ L) (hγ : γ ≤ L)
    (hβ : β ≤ L ∨ (L - β) ^ 2 ≤ (L - α) * (L - γ)) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α * x ^ 2 + 2 * β * x * y + γ * y ^ 2 ≤ L * (x + y) ^ 2 := by
  have hA : 0 ≤ L - α := sub_nonneg.mpr hα
  have hC : 0 ≤ L - γ := sub_nonneg.mpr hγ
  rcases hβ with hβ | hβ
  · have hB : 0 ≤ L - β := sub_nonneg.mpr hβ
    nlinarith [mul_nonneg hA (sq_nonneg x), mul_nonneg hC (sq_nonneg y),
      mul_nonneg hB (mul_nonneg hx hy)]
  · rcases hA.eq_or_lt with h0 | hpos
    · have hB : L - β = 0 := by
        have : (L - β) ^ 2 ≤ 0 := by rw [← h0] at hβ; linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
      nlinarith [mul_nonneg hC (sq_nonneg y)]
    · have key : 0 ≤ (L - α) * ((L - α) * x ^ 2 + 2 * (L - β) * x * y + (L - γ) * y ^ 2) := by
        nlinarith [sq_nonneg ((L - α) * x + (L - β) * y), mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg y)]
      have : 0 ≤ (L - α) * x ^ 2 + 2 * (L - β) * x * y + (L - γ) * y ^ 2 :=
        le_of_mul_le_mul_left (by rw [mul_zero]; exact key) hpos
      nlinarith [this]

/-- `hlam` of `qC_le_refined` from the scalar `2 × 2` checks at each count `N ≤ 4`. -/
theorem hlam_of {r R c M a : ℝ} (lam : ℕ → ℝ)
    (h : ∀ N ≤ 4,
      Single.charge r R c M a N * (1 - 1 / N) ≤ lam N ∧ Single.charge r R c M a (N + 2) ≤ lam N ∧
      (Single.charge r R c M a (N + 1) ≤ lam N ∨
        (lam N - Single.charge r R c M a (N + 1)) ^ 2 ≤
          (lam N - Single.charge r R c M a N * (1 - 1 / N)) *
            (lam N - Single.charge r R c M a (N + 2)))) :
    ∀ N ≤ 4, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Single.charge r R c M a N * (x ^ 2 - x ^ 2 / N) + 2 * Single.charge r R c M a (N + 1) * x * y +
        Single.charge r R c M a (N + 2) * y ^ 2 ≤ lam N * (x + y) ^ 2 := by
  intro N hN x y hx hy
  obtain ⟨h1, h2, h3⟩ := h N hN
  have := two_cop h1 h2 h3 x y hx hy
  have e : Single.charge r R c M a N * (x ^ 2 - x ^ 2 / N) =
      Single.charge r R c M a N * (1 - 1 / N) * x ^ 2 := by ring
  rw [e]; exact this

end Reservations.Exterior.RefinedCount
