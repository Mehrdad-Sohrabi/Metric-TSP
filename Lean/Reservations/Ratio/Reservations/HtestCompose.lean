import Reservations.RestLaw
import Reservations.Occupancy

/-!
# Composing the endpoint reductions into the eight-coordinate test (Draft lines 1322–1361)

The certificate (item 2) is to be stated at the reduced exit mean `p₀ = max(2, 1 + M − q₁)` and at
the endpoints of each table piece, for shifted binomial laws only. This file composes:

* `p0`, `p0_le`, `p0_pos`, `M_le_p0`: with the q₁ bound `1 + M − p ≤ q₁` (worker K, `top_trial`)
  and `p ≥ 2` (`p_bounds`), `p₀ ≤ p`; also `M ≤ p₀`.
* `test_of_endpoints`: the test at the actual `(p, b, H, r)` from the weakened test `testW`
  (`d₂ ↦ 1/2`) at `p₀` and the two endpoints of a table piece (`BInterp.interp_nonneg`, then
  monotonicity in `p`, `BinomialLaw.test_mono`); `test_of_endpoints_flat`: the exact version at a
  fixed endpoint `r` (`ChildMatrix.affine_nonneg`).
* `binLaw_zero`, `occ_bin`, `testW_b_zero_bin`: at `b = 0` (`r = 0`) the test holds for *every*
  shifted binomial law, with no certificate: `M ≤ p₀ (1 − P(N = 0))` by the chord /
  `(1 − q₁) e^{q₁ − M}` argument (`BInterp.occupancy`, `Occupancy.first_trial`).
* `CertAt`, `htest_of_cert`: the per-child, per-law hypothesis of `Stage.TrialInputsBin` from the
  certificate at `p₀` and the endpoints.
-/

noncomputable section
namespace Reservations.Exterior.Compose
open Finset
open BinomialLaw (test binLaw binExp cap)
open BInterp (testW)

/-- The draft's reduced exit mean `p₀ = max(2, 1 + M − q₁)`. -/
def p0 (M q1 : ℝ) : ℝ := max 2 (1 + M - q1)

theorem p0_le {p M q1 : ℝ} (hp : 2 ≤ p) (hq1 : 1 + M - p ≤ q1) : p0 M q1 ≤ p :=
  max_le hp (by linarith)

theorem p0_pos (M q1 : ℝ) : 0 < p0 M q1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem two_le_p0 (M q1 : ℝ) : 2 ≤ p0 M q1 := le_max_left _ _

theorem M_le_p0 {M q1 : ℝ} (hq1 : q1 ≤ 1) : M ≤ p0 M q1 :=
  le_trans (by linarith) (le_max_right _ _)

theorem q1_ge {M q1 : ℝ} : 1 + M - p0 M q1 ≤ q1 := by
  have := le_max_right 2 (1 + M - q1); unfold p0; linarith

/-- The test at the actual `(p, b, H, r)` from the weakened test at `p₀` and two endpoints. -/
theorem test_of_endpoints {P p₀ H H0 H1 d q2 q3 b b0 b1 r0 r1 R c M a l : ℝ} {py : Fin 6 → ℝ}
    {z : Fin 8 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1)
    (hpy : ∀ y, 0 ≤ py y) (hl : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb : b = (1 - l) * b0 + l * b1)
    (hH : H ≤ (1 - l) * H0 + l * H1) (hM : 0 ≤ M) (hMH : 0 ≤ M * H) (hp₀ : 0 < p₀)
    (hpp : p₀ ≤ P) (hz : ∀ j, 0 ≤ z j)
    (c0 : 0 ≤ testW p₀ H0 d q2 q3 py b0 r0 R c M a z)
    (c1 : 0 ≤ testW p₀ H1 d q2 q3 py b1 r1 R c M a z) :
    0 ≤ test P H d q2 q3 py b ((1 - l) * r0 + l * r1) R c M a z :=
  BinomialLaw.test_mono hp₀ hpp hMH
    (BInterp.interp_nonneg hd h2 h3 hpy hl hl1 hr0 hr1 hb0 hb1 hb hH hM
      (mul_nonneg hp₀.le hM) hz c0 c1)

/-- The same at a fixed endpoint `r` (flat rows), with the exact test at both endpoints. -/
theorem test_of_endpoints_flat {P p₀ H H0 H1 d q2 q3 b b0 b1 r R c M a l : ℝ}
    {py : Fin 6 → ℝ} {z : Fin 8 → ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hb : b = (1 - l) * b0 + l * b1) (hH : H ≤ (1 - l) * H0 + l * H1) (hM : 0 ≤ M)
    (hMH : 0 ≤ M * H) (hp₀ : 0 < p₀) (hpp : p₀ ≤ P)
    (c0 : 0 ≤ test p₀ H0 d q2 q3 py b0 r R c M a z)
    (c1 : 0 ≤ test p₀ H1 d q2 q3 py b1 r R c M a z) :
    0 ≤ test P H d q2 q3 py b r R c M a z :=
  BinomialLaw.test_mono hp₀ hpp hMH (ChildMatrix.affine_nonneg hl hl1 hb hH hM z c0 c1)

/-! ### The endpoint `b = 0` holds for every shifted binomial law -/

theorem binLaw_zero (k m : ℕ) (x : ℝ) : binLaw k m x 0 = if k = 0 then (1 - x) ^ m else 0 := by
  unfold binLaw binExp
  beta_reduce
  rw [sum_eq_single 0]
  · by_cases hk : k = 0
    · subst hk; simp [cap]
    · rw [if_neg hk, if_neg]
      · ring
      · intro h
        have := congrArg Fin.val h
        simp only [cap, add_zero, Fin.val_zero] at this
        omega
  · intro j _ hj
    rw [if_neg, zero_mul]
    intro h
    have := congrArg Fin.val h
    simp only [cap, Fin.val_zero] at this
    omega
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos m)) h

theorem one_sub_le_exp (t : ℝ) : 1 - t ≤ Real.exp (-t) := by
  linarith [Real.add_one_le_exp (-t)]

/-- `M ≤ p₀ (1 − P(N = 0))` for trials `1 − d, q₂, q₃` and a shifted binomial remaining count. -/
theorem occ_bin {d q2 q3 x : ℝ} {k m : ℕ} (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1)
    (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) {M : ℝ}
    (hM : M = (1 - d) + q2 + q3 + (k + m * x)) :
    M ≤ p0 M (1 - d) * (1 - d * (1 - q2) * (1 - q3) * binLaw k m x 0) := by
  set p₀ := p0 M (1 - d) with hp
  set B := binLaw k m x 0 with hB
  have hB0 : 0 ≤ B := by
    rw [hB, binLaw_zero]; split_ifs
    · exact pow_nonneg (by linarith [hx.2]) _
    · exact le_rfl
  have hBexp : B ≤ Real.exp (-(k + m * x)) := by
    rw [hB, binLaw_zero]
    split_ifs with hk
    · subst hk
      have h1 : 0 ≤ 1 - x := by linarith [hx.2]
      calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ h1 (one_sub_le_exp x) m
        _ = Real.exp (-((0:ℕ) + m * x)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    · exact (Real.exp_pos _).le
  have hrest : (1 - q2) * (1 - q3) * B ≤ Real.exp (-(q2 + q3 + (k + m * x))) := by
    have e2 := one_sub_le_exp q2
    have e3 := one_sub_le_exp q3
    have h2' : 0 ≤ 1 - q2 := by linarith [h2.2]
    have h3' : 0 ≤ 1 - q3 := by linarith [h3.2]
    calc (1 - q2) * (1 - q3) * B ≤ Real.exp (-q2) * Real.exp (-q3) * Real.exp (-(k + m * x)) := by
          apply mul_le_mul (mul_le_mul e2 e3 h3' (Real.exp_pos _).le) hBexp hB0
          exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(q2 + q3 + (k + m * x))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : (0:ℝ) ≤ k + m * x := add_nonneg (Nat.cast_nonneg k) (mul_nonneg (Nat.cast_nonneg m) hx.1)
    linarith [hd.2, h2.1, h3.1]
  have hMp : M ≤ p₀ := M_le_p0 (by linarith [hd.1])
  have hz0 : 0 ≤ (1 - q2) * (1 - q3) * B :=
    mul_nonneg (mul_nonneg (by linarith [h2.2]) (by linarith [h3.2])) hB0
  have heq : d * (1 - q2) * (1 - q3) * B = d * ((1 - q2) * (1 - q3) * B) := by ring
  refine BInterp.occupancy (two_le_p0 _ _) hM0 hMp ?_ ?_
  · rw [heq]
    have hd1 : d ≤ Real.exp (-(1 - d)) := by
      have := Real.add_one_le_exp (d - 1)
      rw [show -(1 - d) = d - 1 by ring]; linarith
    calc d * ((1 - q2) * (1 - q3) * B) ≤ Real.exp (-(1 - d)) *
          Real.exp (-(q2 + q3 + (k + m * x))) := mul_le_mul hd1 hrest hz0 (Real.exp_pos _).le
      _ = Real.exp (-M) := by rw [← Real.exp_add, hM]; congr 1; ring
  · intro hlo
    rw [heq]
    calc d * ((1 - q2) * (1 - q3) * B) ≤ d * Real.exp (-(q2 + q3 + (k + m * x))) :=
          mul_le_mul_of_nonneg_left hrest hd.1
      _ = (1 - (1 - d)) * Real.exp ((1 - d) - M) := by rw [hM]; congr 1 <;> ring_nf
      _ ≤ (p₀ - M) * Real.exp (1 - p₀) := Occupancy.first_trial q1_ge hlo hMp

/-- At `b = 0`, `r = 0` the (weakened) test holds for every shifted binomial law. -/
theorem testW_b_zero_bin {H d q2 q3 R c a x : ℝ} {k m : ℕ} (hH : H ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1)
    {M : ℝ} (hM : M = (1 - d) + q2 + q3 + (k + m * x)) (z : Fin 8 → ℝ) :
    0 ≤ testW (p0 M (1 - d)) H d q2 q3 (binLaw k m x) 0 0 R c M a z := by
  rw [BInterp.testW_zero]
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : (0:ℝ) ≤ k + m * x := add_nonneg (Nat.cast_nonneg k) (mul_nonneg (Nat.cast_nonneg m) hx.1)
    linarith [hd.2, h2.1, h3.1]
  exact BInterp.test_b_zero hH hM0 (occ_bin hd h2 h3 hx hM) z

/-! ### The hypothesis of `TrialInputsBin` from the certificate -/

/-- The certificate at one parameter point: the weakened test is nonnegative on the simplex. -/
def CertAt (P H d q2 q3 : ℝ) (k m : ℕ) (x b r R c M a : ℝ) : Prop :=
  ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
    0 ≤ testW P H d q2 q3 (binLaw k m x) b r R c M a z

/-- One child, one shifted binomial law: the test at the actual `(p, b, H, r)` from the
certificate at `p₀` and the two endpoints of the table piece containing `b`. -/
theorem htest_of_cert {p H H0 H1 d q2 q3 b b0 b1 r0 r1 R c M a l x : ℝ} {k m : ℕ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hb : b = (1 - l) * b0 + l * b1) (hH : H ≤ (1 - l) * H0 + l * H1) (hH0 : 0 ≤ H)
    (hp : 2 ≤ p) (hq1 : 1 + M - p ≤ 1 - d) (hM : M = (1 - d) + q2 + q3 + (k + m * x))
    (c0 : CertAt (p0 M (1 - d)) H0 d q2 q3 k m x b0 r0 R c M a)
    (c1 : CertAt (p0 M (1 - d)) H1 d q2 q3 k m x b1 r1 R c M a)
    (z : Fin 8 → ℝ) (hz : ∀ j, 0 ≤ z j) (hz1 : ∑ j, z j = 1) :
    0 ≤ test p H d q2 q3 (binLaw k m x) b ((1 - l) * r0 + l * r1) R c M a z := by
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : (0:ℝ) ≤ k + m * x := add_nonneg (Nat.cast_nonneg k) (mul_nonneg (Nat.cast_nonneg m) hx.1)
    linarith [hd.2, h2.1, h3.1]
  have hpy : ∀ y, 0 ≤ binLaw k m x y := fun y => by
    unfold binLaw binExp
    beta_reduce
    refine sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> norm_num) ?_
    have : 0 ≤ 1 - x := by linarith [hx.2]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)) (pow_nonneg this _)
  exact test_of_endpoints hd h2 h3 hpy hl hl1 hr0 hr1 hb0 hb1 hb hH hM0 (mul_nonneg hM0 hH0)
    (p0_pos _ _) (p0_le hp hq1) hz (c0 z hz hz1) (c1 z hz hz1)

end Reservations.Exterior.Compose
