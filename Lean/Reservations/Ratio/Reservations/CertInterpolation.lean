import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear interpolation with a controlled second derivative

The parameters on each mesh step and each reciprocal step have been
rescaled to [0,1]. The hypotheses in `Curvature` concern derivatives
on the open interval only. Continuity at the endpoints suffices.
-/
namespace Reservations.Exterior.CertKernel
open Set
set_option maxHeartbeats 950000

def Curvature (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ ∃ g h : ℝ → ℝ, ∀ x ∈ Ioo (0:ℝ) 1,
    HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x ∧ h x ≤ K

theorem interpolation_lower {f : ℝ → ℝ} {K A u : ℝ}
    (hc : Curvature f K) (hK : 0 ≤ K) (h₀ : A ≤ f 0) (h₁ : A ≤ f 1)
    (hu : u ∈ Icc (0:ℝ) 1) : A - K/8 ≤ f u := by
  obtain ⟨hf,g,h,d⟩ := hc
  have hconc : ConcaveOn ℝ (Icc 0 1) (fun x => f x - K/2 * x^2) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f':=fun x => g x - K*x) (f'':=fun x => h x - K)
      (hf.sub (continuousOn_const.mul (continuousOn_id.pow 2))) ?_ ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hdx : HasDerivAt (fun t => K/2*t^2) (K*x) x := by
        convert ((hasDerivAt_id' x).pow 2).const_mul (K/2) using 1
        ring
      exact ((d x hx).1.sub hdx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hdx : HasDerivAt (fun t => K*t) K x := by
        simpa using (hasDerivAt_id' x).const_mul K
      exact ((d x hx).2.1.sub hdx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonpos.mpr (d x hx).2.2
  have h := hconc.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,zero_pow (by decide : 2 ≠ 0),one_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left h₁ hu.1,mul_nonneg hK (sq_nonneg (2*u-1))]

/-- At two reciprocal positions r=0,1 and two adjacent means s=0,1,
a margin of 0.002 suffices for the stated curvature bounds. -/
theorem two_steps (F : ℝ → ℝ → ℝ) {s r : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1)
    (mean : Curvature (fun t => F t r) (121*(0.01)^2))
    (recip : ∀ x ∈ ({0,1} : Set ℝ), Curvature (F x) (704*4*(1+0.70*4)*(1/2000)^2))
    (margin : ∀ x ∈ ({0,1} : Set ℝ), ∀ y ∈ ({0,1} : Set ℝ), 0.002 ≤ F x y) :
    0 < F s r := by
  have lb (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) :=
    interpolation_lower (recip x hx) (by norm_num) (margin x hx 0 (by simp))
      (margin x hx 1 (by simp)) hr
  have hfinal := interpolation_lower (f:=fun t => F t r) mean (by norm_num)
    (lb 0 (by simp)) (lb 1 (by simp)) hs
  exact lt_of_lt_of_le (by norm_num) hfinal

end Reservations.Exterior.CertKernel
