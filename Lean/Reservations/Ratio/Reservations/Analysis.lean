import Reservations.Rates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Analytic bounds at the common shift
Lower estimates are derived from the series for the actual logarithm.
The last expectation is an interval integral against the uniform measure.
-/
noncomputable section
namespace Reservations.Analysis
open Column Set Finset MeasureTheory
set_option maxHeartbeats 1600000

theorem log_partial {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (∑ i ∈ Finset.range n, 2*(1/(2*(i:ℝ)+1))*(a/(a+2))^(2*i+1)) ≤ Real.log (1+a) :=
  sum_le_hasSum _ (fun i _ => by positivity) (Real.hasSum_log_one_add ha)

theorem clip {a : ℝ} (ha : 0 < a) : a-Real.log (1+a) < a^2/2 := by
  have h := log_partial ha.le 1
  norm_num at h
  have key : a-2*(a/(a+2)) < a^2/2 := by
    field_simp
    nlinarith [sq_pos_of_pos ha, pow_pos ha 3]
  linarith

theorem inverse_log {a : ℝ} (ha : 0 < a) :
    let z := a/(2+a)
    1/Real.log (1+a) < 1/(2*z*(1+z*z/3)) := by
  intro z
  have hz : 0 < z := by unfold z; positivity
  have h := log_partial ha.le 3
  rw [add_comm a 2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  apply one_div_lt_one_div_of_lt (by positivity)
  refine lt_of_lt_of_le ?_ h
  change 2*z*(1+z*z/3) < 0 + 2*(1/(2*((0:ℕ):ℝ)+1))*z^(2*0+1) +
     2*(1/(2*((1:ℕ):ℝ)+1))*z^(2*1+1) + 2*(1/(2*((2:ℕ):ℝ)+1))*z^(2*2+1)
  norm_num
  linarith [pow_pos hz 5]

theorem six_terms {a : ℝ} (ha : 0 ≤ a) :
    let z := a/(a+2)
    2*(z+z^3/3+z^5/5+z^7/7+z^9/9+z^11/11) ≤ Real.log (1+a) := by
  intro z
  refine le_trans ?_ (log_partial ha 6)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  unfold z
  norm_num
  exact le_of_eq (by ring)

theorem rho_pos : 0 < (rho:ℝ) := by exact_mod_cast (by decide +kernel : 0 < rho)
theorem u_pos : 0 < (u:ℝ) := by exact_mod_cast (by decide +kernel : 0 < u)

theorem hlog : 1/Real.log (mu:ℝ) < (Hrho:ℝ) := by
  unfold Hrho mu Column.z
  push_cast
  exact inverse_log rho_pos

theorem clip_at_u : (u:ℝ)-Real.log (1+(u:ℝ)) < (u:ℝ)^2/2 := clip u_pos

theorem shift_log : (Lminus:ℝ) ≤ Real.log ((mu:ℝ)/(1+(u:ℝ))) := by
  let a := ds/(1+u)
  have h₁ : (0:ℝ) ≤ a := by exact_mod_cast (by decide +kernel : 0 ≤ a)
  have h₂ : mu/(1+u) = 1+a := by decide +kernel
  have h₃ : zL = a/(a+2) := by decide +kernel
  rw [show (mu:ℝ)/(1+(u:ℝ)) = 1+(a:ℝ) by exact_mod_cast h₂]
  unfold Lminus
  rw [h₃]
  push_cast
  exact six_terms h₁

def retention (a x : ℝ) := a*x/(1-a*x)
def majorant (a x : ℝ) := a*x + (a^2/(1-a))*x^2

theorem pointwise {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    retention a x ≤ majorant a x := by
  have h : 0 < 1-a*x := by nlinarith [mul_le_mul_of_nonneg_left hx.2 ha]
  have h' : 0 < 1-a := by linarith
  unfold retention majorant
  field_simp
  nlinarith [mul_nonneg (mul_nonneg (pow_nonneg ha 3) (sq_nonneg x)) (sub_nonneg.mpr hx.2)]

theorem moment {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    (∫ x in (0:ℝ)..1, retention a x) ≤ a/2 + a^2/(3*(1-a)) := by
  have hf : ContinuousOn (retention a) (Icc (0:ℝ) 1) := by
    unfold retention
    exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun x hx => ne_of_gt (by change 0 < 1-a*x; nlinarith [mul_le_mul_of_nonneg_left hx.2 ha])
  have hg : Continuous (majorant a) := by unfold majorant; fun_prop
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable_of_Icc zero_le_one) (hg.intervalIntegrable _ _)
    (fun _ hx => pointwise ha ha' hx)) ?_
  unfold majorant
  rw [intervalIntegral.integral_add
    ((show Continuous (fun x : ℝ => a*x) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => a^2/(1-a)*x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  apply le_of_eq
  norm_num
  have hne : 1-a ≠ 0 := by linarith
  field_simp

theorem retention_bound : (∫ x in (0:ℝ)..1, retention (h0:ℝ) x) ≤ (avg:ℝ) := by
  have hl : 0 ≤ (h0:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ h0)
  have hu : (h0:ℝ) < 1 := by exact_mod_cast (by decide +kernel : h0 < 1)
  unfold avg
  push_cast
  exact moment hl hu

end Reservations.Analysis
