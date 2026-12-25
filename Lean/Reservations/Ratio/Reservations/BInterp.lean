import Reservations.BinomialLaw
import Mathlib.Analysis.Convex.Mul

/-!
# Interpolation in `b` between table endpoints (Draft lines 1322–1329)

"At fixed `T, aᵢ` the left side of (ext:matrix) is affine in `b`. On `T = b/2` weaken `d₂` to
`1/2`, making the left side concave on each linear piece of `W`. ... Thus both table endpoints
suffice."

In the `MatrixLaw` model (`test` from `BinomialLaw`):
* `chg_le_zero`, `qC_le_zero`: the pair charges at `r ∈ [0,1]` are at most those at `r = 0`
  (only `d₂ = (1 - r²)/2` depends on `r`; at `r = 0` it is `1/2`).
* `testW`: the test with the pair charges taken at `r = 0` (`d₂` weakened to `1/2`);
  `testW_le_test`: it is a lower bound; `testW_zero`: equality at `r = 0`.
* `Elen_convex`: the expected length charges are convex in `r ≥ 0`.
* `testW_interp`: `testW` dominates the convex combination of its values at two endpoints,
  whenever `b` is the same combination of the endpoint `b`'s, `r ≥ 0` is the same combination of
  the endpoint `r`'s (fixed `T`, or `r = T = b/2`), and the price `H` is at most the combination
  of the endpoint prices (affine `H` on a flat row; `H` convex in `b` on a ramp row, e.g.
  `H = (κ - βb)(1 - b/2) + W(b)` with `β ≥ 0` and `W` affine).
* `interp_nonneg`: hence the test at the interior point follows from the weakened test at the two
  endpoints. With `r₀ = r₁ = 0` (or both `testW` replaced by `test` via `testW_zero`) this is the
  exact affine interpolation.
-/

noncomputable section
namespace Reservations.Exterior.BInterp
open Finset
open MatrixLaw (pr qf qC Elen len chg Out pr_nonneg qf_split)
open MatrixCorner (u u_nonneg u_sum)
open BinomialLaw (test)

/-- The test with the pair charges at `r = 0`, i.e. `d₂` weakened to `1/2`. -/
def testW (P H d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ) : ℝ :=
  (P * (1 - d * (1 - q2) * (1 - q3) * py 0) - M * H) * (∑ j, z j)^2
    - P * M * (b * qC d q2 q3 py 0 R c M a z + (∑ j, z j) * ∑ j, u z j * Elen d q2 q3 py r j)

theorem chg_le_zero {r : ℝ} (R c M a : ℝ) (o : Out) (j k : Fin 8) :
    chg r R c M a o j k ≤ chg 0 R c M a o j k := by
  unfold chg Single.charge Single.pairCharge
  split_ifs <;> nlinarith [sq_nonneg r]

theorem qC_le_zero {d q2 q3 : ℝ} {py : Fin 6 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y) (r R c M a : ℝ)
    {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    qC d q2 q3 py r R c M a z ≤ qC d q2 q3 py 0 R c M a z := by
  unfold qC
  refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (pr_nonneg hd h2 h3 hpy o)
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (chg_le_zero R c M a o j k) (u_nonneg hz j)) (u_nonneg hz k)

theorem testW_le_test {P H d q2 q3 b r R c M a : ℝ} {py : Fin 6 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y) (hb : 0 ≤ b)
    (hPM : 0 ≤ P * M) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    testW P H d q2 q3 py b r R c M a z ≤ test P H d q2 q3 py b r R c M a z := by
  unfold testW test
  rw [qf_split]
  have hq := mul_le_mul_of_nonneg_left (qC_le_zero hd h2 h3 hpy r R c M a hz) hb
  nlinarith [mul_le_mul_of_nonneg_left hq hPM]

theorem testW_zero (P H d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b R c M a : ℝ) (z : Fin 8 → ℝ) :
    testW P H d q2 q3 py b 0 R c M a z = test P H d q2 q3 py b 0 R c M a z := by
  unfold testW test; rw [qf_split]

theorem length_convex {r0 r1 l : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (n : ℕ) :
    Single.lengthCharge ((1 - l) * r0 + l * r1) n ≤
      (1 - l) * Single.lengthCharge r0 n + l * Single.lengthCharge r1 n := by
  have hc := (convexOn_pow n).2 (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr h1)
    (sub_nonneg.mpr hl1) hl (by ring : (1 - l) + l = 1)
  simp only [smul_eq_mul] at hc
  unfold Single.lengthCharge
  calc ((1 - l) * r0 + l * r1) ^ n / n ≤ ((1 - l) * r0 ^ n + l * r1 ^ n) / n :=
        div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
    _ = (1 - l) * (r0 ^ n / n) + l * (r1 ^ n / n) := by ring

theorem len_convex {r0 r1 l : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (o : Out) (j : Fin 8) :
    len ((1 - l) * r0 + l * r1) o j ≤ (1 - l) * len r0 o j + l * len r1 o j := by
  unfold len
  split_ifs
  · exact length_convex h0 h1 hl hl1 5
  · exact length_convex h0 h1 hl hl1 _

theorem Elen_convex {d q2 q3 : ℝ} {py : Fin 6 → ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hpy : ∀ y, 0 ≤ py y)
    {r0 r1 l : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (hl : 0 ≤ l) (hl1 : l ≤ 1) (j : Fin 8) :
    Elen d q2 q3 py ((1 - l) * r0 + l * r1) j ≤
      (1 - l) * Elen d q2 q3 py r0 j + l * Elen d q2 q3 py r1 j := by
  unfold Elen
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  have hp := pr_nonneg hd h2 h3 hpy o
  have := mul_le_mul_of_nonneg_left (len_convex h0 h1 hl hl1 o j) hp
  linarith

theorem comb_ineq {P X M T Q H H0 H1 b b0 b1 E E0 E1 l : ℝ}
    (hb : b = (1 - l) * b0 + l * b1)
    (hH : M * T^2 * H ≤ M * T^2 * ((1 - l) * H0 + l * H1))
    (hE : P * M * T * E ≤ P * M * T * ((1 - l) * E0 + l * E1)) :
    (1 - l) * ((P * (1 - X) - M * H0) * T^2 - P * M * (b0 * Q + T * E0)) +
      l * ((P * (1 - X) - M * H1) * T^2 - P * M * (b1 * Q + T * E1)) ≤
      (P * (1 - X) - M * H) * T^2 - P * M * (b * Q + T * E) := by
  subst hb; nlinarith [hH, hE]

/-- Concavity of the weakened test along a table piece. -/
theorem testW_interp {P H H0 H1 d q2 q3 b b0 b1 r0 r1 R c M a l : ℝ} {py : Fin 6 → ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1)
    (hpy : ∀ y, 0 ≤ py y) (hl : 0 ≤ l) (hl1 : l ≤ 1) (h0 : 0 ≤ r0) (h1 : 0 ≤ r1)
    (hb : b = (1 - l) * b0 + l * b1) (hH : H ≤ (1 - l) * H0 + l * H1)
    (hM : 0 ≤ M) (hPM : 0 ≤ P * M) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j) :
    (1 - l) * testW P H0 d q2 q3 py b0 r0 R c M a z + l * testW P H1 d q2 q3 py b1 r1 R c M a z ≤
      testW P H d q2 q3 py b ((1 - l) * r0 + l * r1) R c M a z := by
  have hT : 0 ≤ ∑ j, z j := sum_nonneg fun j _ => hz j
  have hE : ∑ j, u z j * Elen d q2 q3 py ((1 - l) * r0 + l * r1) j ≤
      (1 - l) * ∑ j, u z j * Elen d q2 q3 py r0 j + l * ∑ j, u z j * Elen d q2 q3 py r1 j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (Elen_convex hd h2 h3 hpy h0 h1 hl hl1 j) (u_nonneg hz j)
    linarith
  unfold testW
  exact comb_ineq hb (mul_le_mul_of_nonneg_left hH (mul_nonneg hM (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hE (mul_nonneg hPM hT))

/-- Both table endpoints suffice: the weakened test at the endpoints of a table piece gives the
test at every interior point. -/
theorem interp_nonneg {P H H0 H1 d q2 q3 b b0 b1 r0 r1 R c M a l : ℝ} {py : Fin 6 → ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1)
    (hpy : ∀ y, 0 ≤ py y) (hl : 0 ≤ l) (hl1 : l ≤ 1) (h0 : 0 ≤ r0) (h1 : 0 ≤ r1)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hb : b = (1 - l) * b0 + l * b1) (hH : H ≤ (1 - l) * H0 + l * H1)
    (hM : 0 ≤ M) (hPM : 0 ≤ P * M) {z : Fin 8 → ℝ} (hz : ∀ j, 0 ≤ z j)
    (e0 : 0 ≤ testW P H0 d q2 q3 py b0 r0 R c M a z)
    (e1 : 0 ≤ testW P H1 d q2 q3 py b1 r1 R c M a z) :
    0 ≤ test P H d q2 q3 py b ((1 - l) * r0 + l * r1) R c M a z := by
  have hbn : 0 ≤ b := by rw [hb]; nlinarith
  have := testW_interp (R := R) (c := c) (a := a) hd h2 h3 hpy hl hl1 h0 h1 hb hH hM hPM hz
  have := testW_le_test (H := H) (r := (1 - l) * r0 + l * r1) (R := R) (c := c) (a := a)
    hd h2 h3 hpy hbn hPM hz
  nlinarith [mul_nonneg (sub_nonneg.mpr hl1) e0, mul_nonneg hl e1]

/-- A ramp-row price `(κ - βb)(1 - b/2) + W` with `β ≥ 0` and `W` affine on the piece is
convex in `b`, so it satisfies the hypothesis `hH` of `interp_nonneg`. -/
theorem ramp_price_convex {κ β w0 w1 b0 b1 l : ℝ} (hβ : 0 ≤ β) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    (κ - β * ((1 - l) * b0 + l * b1)) * (1 - ((1 - l) * b0 + l * b1) / 2) +
        ((1 - l) * w0 + l * w1) ≤
      (1 - l) * ((κ - β * b0) * (1 - b0 / 2) + w0) + l * ((κ - β * b1) * (1 - b1 / 2) + w1) := by
  have : 0 ≤ β * (l * (1 - l)) * (b0 - b1)^2 :=
    mul_nonneg (mul_nonneg hβ (mul_nonneg hl (sub_nonneg.mpr hl1))) (sq_nonneg _)
  nlinarith

/-- At `b = 0` the price is at most one and the length charges vanish at `r = 0`, so the test at
`b = 0` follows from `p P(N > 0) ≥ M` ("At `b = 0` use `p P(N>0) ≥ M`"). -/
theorem test_b_zero {P H d q2 q3 R c M a : ℝ} {py : Fin 6 → ℝ} (hH : H ≤ 1) (hM : 0 ≤ M)
    (hocc : M ≤ P * (1 - d * (1 - q2) * (1 - q3) * py 0)) (z : Fin 8 → ℝ) :
    0 ≤ test P H d q2 q3 py 0 0 R c M a z := by
  unfold test
  rw [qf_split]
  have hE : ∀ j, Elen d q2 q3 py 0 j = 0 := fun j => by
    unfold Elen
    refine sum_eq_zero fun o _ => ?_
    unfold len Single.lengthCharge
    split_ifs
    · simp
    · rcases Nat.eq_zero_or_pos (1 + MatrixLaw.cnt o - MatrixLaw.succ o j) with h | h
      · rw [h]; simp
      · rw [zero_pow (Nat.pos_iff_ne_zero.mp h)]; simp
  simp only [hE, mul_zero, sum_const_zero, zero_mul, add_zero, sub_zero]
  have : 0 ≤ P * (1 - d * (1 - q2) * (1 - q3) * py 0) - M * H := by nlinarith
  exact mul_nonneg this (sq_nonneg _)

/-- "Up to `M = p - 1` use the chord of `1 - exp(-M)`, and above it use
`P(N=0) ≤ (1-q₁)exp(q₁-M) ≤ (p-M)exp(1-p)`": the scalar step, `M ≤ p(1 - P(N=0))`. -/
theorem occupancy {p M z : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M) (hMp : M ≤ p)
    (hz : z ≤ Real.exp (-M)) (hz' : p - 1 ≤ M → z ≤ (p - M) * Real.exp (1 - p)) :
    M ≤ p * (1 - z) := by
  have hpe : p * Real.exp (1 - p) ≤ 1 := by
    have h := Real.add_one_le_exp (p - 1)
    have hpos := Real.exp_pos (p - 1)
    have : Real.exp (1 - p) = (Real.exp (p - 1))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [this, ← div_eq_mul_inv, div_le_one hpos]; linarith
  rcases le_total M (p - 1) with h | h
  · -- chord of the concave function `1 - exp(-M)` on `[0, p-1]`
    set l := M / (p - 1) with hl
    have hp1 : 0 < p - 1 := by linarith
    have hl0 : 0 ≤ l := div_nonneg hM hp1.le
    have hl1 : l ≤ 1 := (div_le_one hp1).mpr h
    have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-(p-1)))
      (sub_nonneg.mpr hl1) hl0 (by ring : (1 - l) + l = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hc
    have hM' : M = l * (p - 1) := by rw [hl]; field_simp
    have he : Real.exp (-M) ≤ (1 - l) + l * Real.exp (1 - p) := by
      have : l * -(p - 1) = -M := by rw [hM']; ring
      rw [this] at hc
      have e2 : Real.exp (-(p - 1)) = Real.exp (1 - p) := by ring_nf
      rw [e2] at hc; linarith
    have : M ≤ p * (l * (1 - Real.exp (1 - p))) := by
      rw [hM']; nlinarith [Real.exp_pos (1 - p)]
    nlinarith
  · have := hz' h
    nlinarith [Real.exp_pos (1 - p)]

end Reservations.Exterior.BInterp
