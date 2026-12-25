import Reservations.HeadNeedExact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The restoration integral in Eq. head:T1, §8

The coarser half-excess estimate discards the benefit from the event
η ≥ e. Here the same random variable z that defines the paper's heads
appears in the volume bound. Its contribution through g is the area
under the distribution function F, divided by 2 − g.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 2500000

def area (e : ℝ) := if e ≤ 1/154 then 77*e^2 else e-1/308

theorem cutoff : (1:ℝ)/154 ≤ (Column.g:ℝ) := by norm_num [Column.g]
theorem denominator : 0 < 2 - (Column.g:ℝ) := by norm_num [Column.g]

theorem ramp_integrable (e a b : ℝ) :
    IntervalIntegrable (fun z : ℝ => max 0 (e-z/154)) MeasureTheory.volume a b :=
  (continuous_const.max (continuous_const.sub (continuous_id.div_const 154))).intervalIntegrable _ _

theorem ramp_before {e t : ℝ} (ht : 0 ≤ t) (h : t ≤ 154*e) :
    (∫ z in (0:ℝ)..t, max 0 (e-z/154)) = e*t-t^2/308 := by
  have heq : (∫ z in (0:ℝ)..t, max 0 (e-z/154)) = ∫ z in (0:ℝ)..t, e-z/154 := by
    refine intervalIntegral.integral_congr ?_
    intro z hz
    rw [Set.uIcc_of_le ht] at hz
    exact max_eq_right (by linarith [hz.2])
  have deriv : ∀ z ∈ Set.uIcc (0:ℝ) t, HasDerivAt (fun y : ℝ => e*y-y^2/308) (e-z/154) z := by
    intro z _
    have h1 := (hasDerivAt_id z).const_mul e
    have h2 := (hasDerivAt_pow 2 z).div_const (308:ℝ)
    convert h1.sub h2 using 1
    · funext y; rfl
    norm_num
    ring
  have hint : IntervalIntegrable (fun z : ℝ => e-z/154) MeasureTheory.volume 0 t :=
    (continuous_const.sub (continuous_id.div_const 154)).intervalIntegrable _ _
  rw [heq,intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hint]
  ring

theorem area_eq {e : ℝ} (he : 0 ≤ e) :
    (∫ z in (0:ℝ)..1, max 0 (e-z/154)) = area e := by
  unfold area
  split
  · rename_i hs
    have hz : (∫ z in (154*e)..1, max 0 (e-z/154)) = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun z hz => ?_)
      rw [Set.uIoc_of_le (by linarith : 154*e ≤ 1)] at hz
      exact max_eq_left (by linarith only [hz.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (ramp_integrable e 0 (154*e))
        (ramp_integrable e (154*e) 1),hz,ramp_before (by positivity) le_rfl]
    ring
  · rename_i hs
    rw [ramp_before zero_le_one (by linarith : (1:ℝ) ≤ 154*e)]
    ring

/-- Keep the half-excess and large-excess bounds when they are tighter. -/
def restore (e : ℝ) : ℝ :=
  if 0 ≤ e then min (restoreBound e) (area e / (2-(Column.g:ℝ))) else restoreBound e

theorem restore_le (e : ℝ) : restore e ≤ restoreBound e := by
  unfold restore
  split
  · exact min_le_left _ _
  exact le_rfl

theorem restore_half {e : ℝ} (he : 0 ≤ e) : restore e ≤ e/2 := by
  refine (restore_le e).trans ?_
  unfold restoreBound
  split
  · exact sub_le_self _ (div_nonneg (le_max_left _ _) (by norm_num))
  exact le_of_eq (max_eq_right (by linarith))

theorem cap_integral {n : ℕ} (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) :
    (∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x r z U)) ≤
      restore (cutSum (splitPoint x r) U - 2) := by
  have h := capPos_integral_restore x r U
  set e := cutSum (splitPoint x r) U - 2
  unfold restore
  split
  · rename_i he
    refine le_min h ?_
    have bound (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
        max 0 (PrimaryFlow.Program.volumeCap x r z U) ≤
          max 0 (e-z/154) / (2-(Column.g:ℝ)) := by
      unfold PrimaryFlow.Program.volumeCap
      rw [Retention.threshold]
      refine max_le (div_nonneg (le_max_left _ _) denominator.le)
        ((min_le_right _ _).trans (div_le_div_of_nonneg_left (le_max_left _ _) denominator ?_))
      linarith only [cutoff,hz.2]
    have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (capPos_integrable x r U) ((ramp_integrable e 0 1).div_const (2-(Column.g:ℝ))) bound
    rw [intervalIntegral.integral_div,area_eq he] at hi
    exact hi
  exact h

end Reservations.Laminar.HeadT1
