import Reservations.CertPoissonSeries

noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 350000
set_option maxRecDepth 3000

private theorem sum23_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 3) :
    0 ≤ partialSum 23 x := by
  have hex : Real.exp x ≤ 27 := by
    refine (Real.exp_le_exp.mpr hx.2).trans ?_
    rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by norm_num)
  have hlow : (1:ℝ) / 27 ≤ Real.exp (-x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hex
  have ht : term (23+1) x ≤ (1:ℝ)/27 := by
    change (-x)^24 / ((24:ℕ).factorial : ℝ) ≤ _
    rw [Even.neg_pow (show Even 24 by decide)]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _)
      (by positivity : (0:ℝ) ≤ (24:ℕ).factorial)).trans ?_
    rw [show (24:ℕ).factorial = 620448401733239439360000 by decide]
    norm_num
  have h := (exp_bracket hx.1).2
  change _ ≤ partialSum (23+1) _ at h
  rw [partialSum_succ] at h
  linarith only [h,ht,hlow]

theorem sum24_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 3) :
    partialSum 24 x ≤ 1 := by
  have h : AntitoneOn (partialSum 24) (Set.Icc (0:ℝ) 3) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (partialSum_deriv 24 y).continuousAt.continuousWithinAt)
      (fun y _ => (partialSum_deriv 24 y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(partialSum_deriv 24 y).deriv]
    change term (23+1) y - partialSum (23+1) y ≤ 0
    rw [partialSum_succ]
    linarith only [sum23_nonneg (interior_subset hy)]
  simpa only [partialSum_zero] using h (show (0:ℝ) ∈ Set.Icc (0:ℝ) 3 by simp) hx hx.1

theorem probsP_top {s : ℕ} (hs : s ≤ 300) : (probsP s).h0 ≤ 100000000 := by
  have hp := tden_pos
  have hs₀ : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hs₁ : (s:ℝ) ≤ 300 := by exact_mod_cast hs
  have h := sum24_le (x:=(s:ℝ)/100) (by constructor <;> linarith)
  rw [← taylor_numerator s, div_le_iff₀ hp, one_mul, sub_le_iff_le_add] at h
  have hn : tayE s ≤ tden + tayO s := by exact_mod_cast h
  have hq : poissonUpper s ≤ tden := Nat.sub_le_iff_le_add.mpr hn
  have hu : 100000000 * s^0 * poissonUpper s ≤ 100000000 * tden := by
    simpa using Nat.mul_le_mul_left 100000000 hq
  exact ceil_le_cap (show 0 < tden by decide) hu

theorem probs_top {n s : ℕ} (hs : s ≤ 300) : (probs n s).h0 ≤ 100000000 := by
  cases n with
  | zero => exact probsP_top hs
  | succ n => exact probsB_top (s:=s) (Nat.succ_pos n)

end Reservations.Exterior.CertKernel
