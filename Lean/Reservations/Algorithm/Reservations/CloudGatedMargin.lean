import Reservations.CloudWallRegion
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A fixed nonnegative margin can pay an additional threshold cost
throughout the interval where a special wall can occur. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls.Pruned
open Finset TSPGap RecursiveTSP HeadPole Column
open scoped Classical
set_option maxHeartbeats 1400000

theorem gamma_strict : 0 < (gamma:ℝ) := by
  exact_mod_cast (show (0:ℚ) < gamma by decide +kernel)

def instalment (e b z : ℝ) := b / ((gamma:ℝ) * Child.distribution e) * binary z (154*e)

theorem instalment_nn {e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b) (z : ℝ) :
    0 ≤ instalment e b z :=
  mul_nonneg (div_nonneg hb (mul_nonneg gamma_strict.le (F_nn he)))
    (ite_nonneg zero_le_one le_rfl)

theorem instalment_bound {e b z p v : ℝ} (lo : 0 ≤ z) (hi : z < 154 * e)
    (pay : (gamma:ℝ) * (p * (e * Child.distribution e)) ≤
      b + (gamma:ℝ) * (Child.distribution e * v)) :
    p * e ≤ instalment e b z + v := by
  have hf := lt_min zero_lt_one (lo.trans_lt hi)
  have pos : 0 < (gamma:ℝ) * Child.distribution e := mul_pos gamma_strict hf
  rw [instalment,binary,ite_eq_left hi,mul_one,← sub_le_iff_le_add,le_div_iff₀ pos]
  linarith only [pay]

theorem instalment_integrable (e b : ℝ) :
    IntervalIntegrable (instalment e b) MeasureTheory.volume 0 1 :=
  (stepFn_integrable (154*e)).const_mul _

theorem instalment_price {e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b) :
    (gamma:ℝ) * (∫ z in (0:ℝ)..1, instalment e b z) ≤ b := by
  have cap : (∫ z in (0:ℝ)..1, binary z (154*e)) ≤ Child.distribution e := by
    apply (step_integral_le _).trans
    rw [max_eq_right (mul_nonneg (by norm_num) he)]
    exact le_rfl
  rw [show instalment e b = fun z => b / ((gamma:ℝ) * Child.distribution e) * binary z (154*e)
      from rfl,intervalIntegral.integral_const_mul]
  have nn := mul_nonneg gamma_strict.le (F_nn he)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cap (div_nonneg hb nn)) gamma_strict.le) ?_
  rw [mul_left_comm]
  rcases nn.eq_or_lt with eq|pos
  · rw [← eq,mul_zero]; exact hb
  rw [div_mul_cancel₀ _ pos.ne']

variable {ι : Type} [Fintype ι] (e b : ι → ℝ)

def coverage (z : ℝ) := ∑ i, instalment (e i) (b i) z

theorem coverage_integrable : IntervalIntegrable (coverage e b) MeasureTheory.volume 0 1 := by
  have h := IntervalIntegrable.sum (univ : Finset ι) fun i _ => instalment_integrable (e i) (b i)
  convert h using 1
  funext z
  simp [coverage,Finset.sum_apply]

theorem coverage_price (he : ∀ i, 0 ≤ e i) (hb : ∀ i, 0 ≤ b i) :
    (gamma:ℝ) * (∫ z in (0:ℝ)..1, coverage e b z) ≤ ∑ i, b i := by
  unfold coverage
  rw [intervalIntegral.integral_finsetSum fun i _ => instalment_integrable (e i) (b i),mul_sum]
  exact sum_le_sum fun i _ => instalment_price (he i) (hb i)

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.coverage_price
