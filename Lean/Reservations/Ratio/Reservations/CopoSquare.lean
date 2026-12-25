import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Soundness of successive square completion (Draft lines 1402–1408)

"For each control use successive square completion. Dropping positive off-diagonal entries in a
pivot row and column decreases the form on nonnegative vectors. For a positive pivot the remaining
square is nonnegative and we continue with the Schur complement. Skip a zero row. A negative pivot
or a zero pivot with a remaining nonzero row fails this sufficient test."

This is the mathematical core of any kernel copositivity checker for the dense test:

* `qform`: the quadratic form `∑ⱼ ∑ₖ zⱼ zₖ Xⱼₖ`; `Copos X`: it is nonnegative on the
  nonnegative orthant.
* `qform_succ`: splitting off the first coordinate.
* `copos_step`: one pivot step. If the pivot `p = X₀₀ ≥ 0`, the negative parts of the first row
  and column are bounded by `nⱼ ≥ 0`, and the reduced matrix `S` satisfies `S ≤ X'` and
  `p S ≤ p X' − n nᵀ` entrywise (any rounding of the Schur complement downwards), then `X` is
  copositive as soon as `S` is. At `p = 0` the second condition forces `n = 0` (a skipped row).
* `copos_mono`: an entrywise smaller copositive matrix certifies a larger one.
-/

namespace Reservations.Exterior.CopoSquare
open Finset

/-- The quadratic form `zᵀ X z`. -/
def qform {n : ℕ} (X : Fin n → Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ k, z j * z k * X j k

/-- `X` is copositive: `zᵀ X z ≥ 0` on the nonnegative orthant. -/
def Copos {n : ℕ} (X : Fin n → Fin n → ℝ) : Prop :=
  ∀ z : Fin n → ℝ, (∀ j, 0 ≤ z j) → 0 ≤ qform X z

theorem qform_succ {n : ℕ} (X : Fin (n+1) → Fin (n+1) → ℝ) (z : Fin (n+1) → ℝ) :
    qform X z = z 0 * z 0 * X 0 0 + z 0 * ∑ k : Fin n, z k.succ * (X 0 k.succ + X k.succ 0)
      + qform (fun j k : Fin n => X j.succ k.succ) (fun j => z j.succ) := by
  unfold qform
  simp only [Fin.sum_univ_succ, mul_sum, sum_add_distrib]
  have h : ∀ k : Fin n, z 0 * (z k.succ * (X 0 k.succ + X k.succ 0)) =
      z 0 * z k.succ * X 0 k.succ + z k.succ * z 0 * X k.succ 0 := fun k => by ring
  simp only [h, sum_add_distrib]
  ring

theorem copos_mono {n : ℕ} {X Y : Fin n → Fin n → ℝ} (hXY : ∀ j k, Y j k ≤ X j k)
    (hY : Copos Y) : Copos X := by
  intro z hz
  refine (hY z hz).trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_)
  exact mul_le_mul_of_nonneg_left (hXY j k) (mul_nonneg (hz j) (hz k))

/-- One square-completion step. -/
theorem copos_step {n : ℕ} (X : Fin (n+1) → Fin (n+1) → ℝ) (nv : Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) (hp : 0 ≤ X 0 0) (hn : ∀ j, 0 ≤ nv j)
    (hrow : ∀ j, -nv j ≤ X 0 j.succ) (hcol : ∀ j, -nv j ≤ X j.succ 0)
    (hS : ∀ j k, S j k ≤ X j.succ k.succ)
    (hS2 : ∀ j k, X 0 0 * S j k ≤ X 0 0 * X j.succ k.succ - nv j * nv k)
    (hcop : Copos S) : Copos X := by
  intro z hz
  set p := X 0 0 with hpdef
  set z' : Fin n → ℝ := fun j => z j.succ with hz'
  have hz'0 : ∀ j, 0 ≤ z' j := fun j => hz j.succ
  set N := ∑ k : Fin n, z' k * nv k with hN
  have hN0 : 0 ≤ N := sum_nonneg fun k _ => mul_nonneg (hz'0 k) (hn k)
  have hmid : -(2 * N) ≤ ∑ k : Fin n, z k.succ * (X 0 k.succ + X k.succ 0) := by
    rw [hN, mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun k _ => ?_
    have := hrow k
    have := hcol k
    have := hz k.succ
    simp only [hz']
    nlinarith
  have h0 := hz 0
  have hsplit := qform_succ X z
  have hS0 := hcop z' hz'0
  rcases eq_or_lt_of_le hp with hp0 | hppos
  · -- zero pivot: the row must vanish
    have hnz : ∀ j, nv j = 0 := fun j => by
      have := hS2 j j
      rw [← hp0, zero_mul, zero_mul, zero_sub] at this
      nlinarith [hn j, sq_nonneg (nv j)]
    have hN' : N = 0 := by rw [hN]; exact sum_eq_zero fun k _ => by rw [hnz k, mul_zero]
    have hle : qform S z' ≤ qform (fun j k : Fin n => X j.succ k.succ) z' :=
      sum_le_sum fun j _ => sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hS j k) (mul_nonneg (hz'0 j) (hz'0 k))
    rw [hsplit]
    have : 0 ≤ z 0 * ∑ k : Fin n, z k.succ * (X 0 k.succ + X k.succ 0) := by
      apply mul_nonneg h0; rw [hN'] at hmid; linarith
    have : 0 ≤ z 0 * z 0 * p := mul_nonneg (mul_nonneg h0 h0) hp
    linarith
  · -- positive pivot: complete the square
    have hle : p * qform S z' ≤ p * qform (fun j k : Fin n => X j.succ k.succ) z' - N * N := by
      have e1 : N * N = ∑ j, ∑ k, z' j * z' k * (nv j * nv k) := by
        rw [hN, sum_mul_sum]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      rw [e1]
      unfold qform
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_left (hS2 j k) (mul_nonneg (hz'0 j) (hz'0 k))
      nlinarith
    have hsq : 0 ≤ (p * z 0 - N) ^ 2 := sq_nonneg _
    have hmid' : -(2 * N) * z 0 ≤ z 0 * ∑ k : Fin n, z k.succ * (X 0 k.succ + X k.succ 0) := by
      have := mul_le_mul_of_nonneg_left hmid h0
      linarith
    have key : 0 ≤ p * qform X z := by
      rw [hsplit]
      have : 0 ≤ p * qform S z' := mul_nonneg hppos.le hS0
      nlinarith
    rcases le_or_gt 0 (qform X z) with h | h
    · exact h
    · nlinarith

end Reservations.Exterior.CopoSquare
