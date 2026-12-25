import Reservations.CertBinomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Taylor enclosures for the Poisson limit

Multiplying the partial sum by exp x reduces its derivative to the
final term multiplied by exp x. Its sign gives the two one-sided
bounds for the degrees used by the integer checker.
-/

noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def term (j : ℕ) (x : ℝ) := (-x)^j / (j.factorial : ℝ)

def partialSum (n : ℕ) (x : ℝ) := ∑ j ∈ range (n+1), term j x

theorem partialSum_succ (n : ℕ) (x : ℝ) :
    partialSum (n+1) x = partialSum n x + term (n+1) x :=
  sum_range_succ _ _

theorem term_deriv (n : ℕ) (x : ℝ) : HasDerivAt (term (n+1)) (-(term n x)) x := by
  have h := ((((hasDerivAt_id' x).neg).pow (n+1)).div_const (((n+1).factorial : ℕ):ℝ))
  convert h using 1
  · rfl
  change -term n x = ((↑(n + 1 : ℕ) : ℝ) * (-x)^n * -1) / ((n+1).factorial:ℝ)
  unfold term
  rw [Nat.factorial_succ]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem partialSum_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (partialSum n) (term n x - partialSum n x) x := by
  induction n with
  | zero =>
    have hf : partialSum 0 = (fun _ => (1:ℝ)) := by funext y; simp [partialSum,term]
    rw [hf]
    simpa [term] using (hasDerivAt_const x (1 : ℝ))
  | succ n ih =>
    convert ih.add (term_deriv n x) using 1
    · funext y; exact partialSum_succ n y
    · rw [partialSum_succ]; ring

theorem product_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u => partialSum n u * Real.exp u) (term n x * Real.exp x) x := by
  convert (partialSum_deriv n x).mul (Real.hasDerivAt_exp x) using 1
  ring

theorem partialSum_zero (n : ℕ) : partialSum n 0 = 1 := by
  induction n with
  | zero => simp [partialSum, term]
  | succ n ih => simp [partialSum_succ, ih, term]

theorem exp_bracket {x : ℝ} (hx : 0 ≤ x) :
    partialSum 23 x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ partialSum 24 x := by
  have h₁ : AntitoneOn (fun u => partialSum 23 u * Real.exp u) (Set.Ici (0:ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun y _ => (product_deriv 23 y).continuousAt.continuousWithinAt)
      (fun y _ => (product_deriv 23 y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have h : 0 ≤ y := interior_subset hy
    rw [(product_deriv 23 y).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    unfold term
    exact div_nonpos_of_nonpos_of_nonneg (by rw [neg_pow]; norm_num; positivity) (by positivity)
  have h₂ : MonotoneOn (fun u => partialSum 24 u * Real.exp u) (Set.Ici (0:ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y _ => (product_deriv 24 y).continuousAt.continuousWithinAt)
      (fun y _ => (product_deriv 24 y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(product_deriv 24 y).deriv]
    unfold term
    positivity
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
  constructor
  · simpa only [partialSum_zero, Real.exp_zero, mul_one] using h₁ (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) hx hx
  · simpa only [partialSum_zero, Real.exp_zero, mul_one] using h₂ (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) hx hx

theorem fct_eq (n : ℕ) : fct n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fct, ih, Nat.factorial_succ]; rfl

def tden : ℕ := 100^24 * 620448401733239439360000

theorem tden_pos : (0:ℝ) < tden := by norm_num [tden]

theorem tay_exact (s j : ℕ) (hj : j ≤ 24) :
    (tay s j : ℝ) / tden = ((s:ℝ)/100)^j / (j.factorial:ℝ) := by
  have hfac : (620448401733239439360000 : ℕ) = Nat.factorial 24 := by decide
  have hdiv : (620448401733239439360000 : ℕ) / j.factorial * j.factorial =
      620448401733239439360000 :=
    Nat.div_mul_cancel (hfac.symm ▸ Nat.factorial_dvd_factorial hj)
  have hreal : ((620448401733239439360000 / j.factorial : ℕ):ℝ) * j.factorial =
      620448401733239439360000 := by exact_mod_cast hdiv
  have hjp : (0:ℝ) < j.factorial := by positivity
  have he := (eq_div_iff hjp.ne').mpr hreal
  change ((s^j * 100^(24-j) * (620448401733239439360000 / fct j) : ℕ):ℝ) / _ = _
  rw [fct_eq]
  have hpow : (100:ℝ)^24 = 100^j * 100^(24-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  simp only [tden, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he, div_pow]
  rw [hpow]
  field_simp

end Reservations.Exterior.CertKernel
