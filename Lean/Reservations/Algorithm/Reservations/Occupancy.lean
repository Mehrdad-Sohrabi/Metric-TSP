import Reservations.BInterp

/-!
# The `b = 0` endpoint for a sum of independent trials (Draft lines 1323–1325)

"At `b = 0` use `p P(N>0) ≥ M`. Up to `M = p - 1` use the chord of `1 - exp(-M)`, and above it use
`P(N=0) ≤ (1-q₁)exp(q₁-M) ≤ (p-M)exp(1-p)`."

* `probCount_zero`: `P(N = 0) = ∏ (1 - qⱼ)`.
* `prod_le_exp`: `∏ (1 - qⱼ) ≤ exp(-∑ qⱼ)`.
* `first_trial`: `(1-q₁)exp(q₁-M) ≤ (p-M)exp(1-p)` when `q₁ ≥ 1 + M - p` (the draft's bound on the
  largest parameter, from interlacing; an input here).
* `occupancy_trials`: hence `M ≤ p(1 - P(N = 0))` for a sum of independent trials of total mean
  `M ≤ p`, `p ≥ 2`, with one parameter at least `1 + M - p`.
* `test_b_zero_trials`: the matrix test at `b = 0` (with `H ≤ 1`) for such trials.
-/

noncomputable section
namespace Reservations.Exterior.Occupancy
open Finset TSPGap TSPGap.Bernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem probCount_zero (q : ι → ℝ) : probCount q 0 = ∏ i, (1 - q i) := by
  rw [probCount_def, powersetCard_zero, sum_singleton]
  simp [atomProb]

theorem prod_le_exp (q : ι → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (s : Finset ι) :
    ∏ i ∈ s, (1 - q i) ≤ Real.exp (-∑ i ∈ s, q i) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hq i).2) fun i _ => ?_
  linarith [Real.add_one_le_exp (-q i)]

theorem first_trial {p M q1 : ℝ} (hq1 : 1 + M - p ≤ q1) (hM : p - 1 ≤ M) (hMp : M ≤ p) :
    (1 - q1) * Real.exp (q1 - M) ≤ (p - M) * Real.exp (1 - p) := by
  set t := q1 - (1 + M - p) with ht
  set s := p - M with hs
  have ht0 : 0 ≤ t := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hs0 : 0 ≤ s := by linarith
  have e1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have e2 : s - t ≤ s * Real.exp (-t) := by nlinarith
  have e3 : (s - t) * Real.exp t ≤ s := by
    have := mul_le_mul_of_nonneg_right e2 (Real.exp_pos t).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have e4 : (1 - q1) * Real.exp (q1 - M) = (s - t) * Real.exp t * Real.exp (1 - p) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    · rw [ht, hs]; ring
    · rw [ht]; ring_nf
  rw [e4]
  exact mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le

/-- `p P(N > 0) ≥ M` for a sum of independent trials. -/
theorem occupancy_trials (q : ι → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (i1 : ι) {p M : ℝ}
    (hp : 2 ≤ p) (hM : ∑ i, q i = M) (hMp : M ≤ p) (hq1 : 1 + M - p ≤ q i1) :
    M ≤ p * (1 - probCount q 0) := by
  have hM0 : 0 ≤ M := hM ▸ sum_nonneg fun i _ => (hq i).1
  refine BInterp.occupancy hp hM0 hMp ?_ ?_
  · rw [probCount_zero, ← hM]; exact prod_le_exp q hq univ
  · intro h
    rw [probCount_zero, ← mul_prod_erase univ (fun i => 1 - q i) (mem_univ i1)]
    have hrest : ∑ i ∈ univ.erase i1, q i = M - q i1 := by
      rw [← hM, ← add_sum_erase univ q (mem_univ i1)]; ring
    have hle := prod_le_exp q hq (univ.erase i1)
    rw [hrest] at hle
    have h1 : 0 ≤ 1 - q i1 := sub_nonneg.mpr (hq i1).2
    calc (1 - q i1) * ∏ i ∈ univ.erase i1, (1 - q i)
        ≤ (1 - q i1) * Real.exp (-(M - q i1)) := mul_le_mul_of_nonneg_left hle h1
      _ = (1 - q i1) * Real.exp (q i1 - M) := by ring_nf
      _ ≤ (p - M) * Real.exp (1 - p) := first_trial hq1 h hMp

/-- The matrix test at `b = 0` for trials `1, 2, 3` and a remaining count with law `py`, as soon as
`p P(N > 0) ≥ M`. -/
theorem test_b_zero_trials {P H d q2 q3 R c M a : ℝ} {py : Fin 6 → ℝ} (hH : H ≤ 1) (hM : 0 ≤ M)
    (hocc : M ≤ P * (1 - d * (1 - q2) * (1 - q3) * py 0)) (z : Fin 8 → ℝ) :
    0 ≤ BinomialLaw.test P H d q2 q3 py 0 0 R c M a z :=
  BInterp.test_b_zero hH hM hocc z

end Reservations.Exterior.Occupancy
