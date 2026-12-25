import Reservations.CertTaylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Integer Poisson probabilities

For mesh parameter s in hundredths, the data in `probsP` enclose the
first five probabilities of the Poisson law of mean s/100. Lower sums
are clamped at zero by natural subtraction.
-/

noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

private theorem fold_sum (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun a i => Nat.add a (f i)) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, sum_range_succ]
    rfl

private theorem split_sum (n : ℕ) (x : ℝ) :
    (∑ i ∈ range (n+1), x^(2*i) / ((2*i).factorial : ℝ)) -
      (∑ i ∈ range n, x^(2*i+1) / ((2*i+1).factorial : ℝ)) = partialSum (2*n) x := by
  induction n with
  | zero => simp [partialSum, term]
  | succ n ih =>
    rw [sum_range_succ _ (n+1), sum_range_succ (fun i => x^(2*i+1) / ((2*i+1).factorial : ℝ)) n, show 2*(n+1) = 2*n+1+1 by omega,
      partialSum_succ, partialSum_succ, ← ih]
    have he : (-x)^(2*n+1+1) = x^(2*n+1+1) := by
      exact Even.neg_pow (show Even (2*n+1+1) from ⟨n+1, by omega⟩) x
    have ho : (-x)^(2*n+1) = -(x^(2*n+1)) := by
      rw [pow_succ, pow_succ x, Even.neg_pow (even_two_mul n), mul_neg]
    unfold term
    rw [he,ho,neg_div]
    ring

theorem taylor_numerator (s : ℕ) :
    ((tayE s:ℝ) - tayO s) / tden = partialSum 24 ((s:ℝ)/100) := by
  have h₀ : tayE s = ∑ i ∈ range 13, tay s (2*i) := fold_sum (fun i => tay s (2*i)) 13
  have h₁ : tayO s = ∑ i ∈ range 12, tay s (2*i+1) := fold_sum (fun i => tay s (2*i+1)) 12
  have sum_div (f : ℕ → ℝ) (n : ℕ) (b : ℝ) :
      (∑ i ∈ range n, f i)/b = ∑ i ∈ range n, f i/b := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [h₀,h₁,sub_div,Nat.cast_sum,Nat.cast_sum,sum_div,sum_div]
  let f := fun j : ℕ => ((s:ℝ)/100)^j / (j.factorial:ℝ)
  have he : (∑ i ∈ range 13, (tay s (2*i):ℝ)/tden) = ∑ i ∈ range 13, f (2*i) := by
    refine sum_congr rfl fun i hi => tay_exact _ _ ?_
    have := mem_range.mp hi
    omega
  have ho : (∑ i ∈ range 12, (tay s (2*i+1):ℝ)/tden) = ∑ i ∈ range 12, f (2*i+1) := by
    refine sum_congr rfl fun i hi => tay_exact _ _ ?_
    have := mem_range.mp hi
    omega
  rw [he,ho]
  exact split_sum 12 _

def poissonUpper (s : ℕ) := tayE s - tayO s
def poissonLower (s : ℕ) := poissonUpper s - s^24

theorem poisson_bounds (s : ℕ) :
    (poissonLower s:ℝ)/tden ≤ Real.exp (-((s:ℝ)/100)) ∧
    Real.exp (-((s:ℝ)/100)) ≤ (poissonUpper s:ℝ)/tden := by
  have hp := tden_pos
  obtain ⟨hl,hu⟩ := exp_bracket (show 0 ≤ (s:ℝ)/100 by positivity)
  have e := taylor_numerator s
  have hpos : 0 < ((tayE s:ℝ)-tayO s)/tden :=
    (Real.exp_pos _).trans_le (hu.trans_eq e.symm)
  have h : (tayO s:ℝ) ≤ tayE s := by
    rw [lt_div_iff₀ hp, zero_mul] at hpos
    linarith
  have he : (poissonUpper s:ℝ)/tden = partialSum 24 ((s:ℝ)/100) := by
    rw [poissonUpper, Nat.cast_sub (by exact_mod_cast h : tayO s ≤ tayE s)]
    exact e
  refine ⟨?_,hu.trans_eq he.symm⟩
  unfold poissonLower
  by_cases ht : s^24 ≤ poissonUpper s
  · have hv : tay s 24 = s^24 := by
      change s^24 * 100^(24-24) * (620448401733239439360000 / fct 24) = _
      rw [show 620448401733239439360000 / fct 24 = 1 by decide]
      simp
    rw [Nat.cast_sub ht, sub_div, he, ← hv, tay_exact s 24 le_rfl]
    rw [show 24 = 23+1 from rfl, partialSum_succ]
    have hterm : term 24 ((s:ℝ)/100) = ((s:ℝ)/100)^24 / (24:ℕ).factorial := by
      unfold term; rw [neg_pow]; norm_num
    rw [hterm, add_sub_cancel_right]
    exact hl
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht), Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

end Reservations.Exterior.CertKernel
