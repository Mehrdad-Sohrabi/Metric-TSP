import Reservations.ProposalDiscount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Both §8 factor comparisons necessary for any remaining chart charge

For a surviving cell the unused part of the parent rate is spread over
the largest possible uncovered amount. For a removed cell the multiplier
is the actual activation rate. This calculation only concerns the two
explicit scalar factors. It makes no assumption on the vertex table.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole Column Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500

def benchmark (e : ℝ) := 1 - (parentRate e - Child.distribution e * (1.5*e))/(1/2-e)
def multiplier (removed : Prop) (e a : ℝ) := if removed then a else benchmark e

theorem benchmark_le (e : ℝ) (hn : 0 ≤ e) (he : e ≤ 0.24) : benchmark e ≤ 1 := by
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (rate_low_enough hn
    (he.trans (by norm_num [y])))) (by linarith only [he]))

theorem charge_le {removed : Prop} {e a t : ℝ}
    (hn : 0 ≤ e) (he : e ≤ 0.24) (ha : removed → 0 ≤ a) (ht : 0 < t)
    (hu : t ≤ 1/2-e) : charge removed e a t ≤ multiplier removed e a * t := by
  have h := mul_le_of_le_one_left ht.le (F_le e)
  rw [multiplier,charge]
  split
  · rename_i hr
    exact mul_le_mul_of_nonneg_left h (ha hr)
  have hb := benchmark_le e hn he
  have hm := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb)
  have eq : (1 - benchmark e) * (1/2-e) = parentRate e - Child.distribution e * (1.5*e) := by
    rw [benchmark,sub_sub_cancel,div_mul_cancel₀ _ (ne_of_gt (ht.trans_le hu))]
  rw [eq] at hm
  linarith only [hm,h]

private theorem two_tests {e u T l t b : ℝ}
    (h : (K:ℝ)*Small.guaranteed e u T l t < b*t) (ht : 0 < t) :
    (K:ℝ)*min (Small.factorI e u T) (Small.factorY e u T) < b ∧
    (K:ℝ)*min (Small.fullI e u T (Small.correction e)) (Small.fullY e u T)*t <
      b*t+(K:ℝ)*Real.exp (-1)*l := by
  have hK : 0 ≤ (K:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ K)
  constructor
  · have hm : t * min (Small.factorI e u T) (Small.factorY e u T) ≤
        Small.guaranteed e u T l t := by
      rw [Small.guaranteed]
      exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le).trans (le_max_left _ _))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le).trans (le_max_left _ _))
    have hh := (mul_le_mul_of_nonneg_left hm hK).trans_lt h
    rw [mul_comm t,←mul_assoc] at hh
    exact lt_of_mul_lt_mul_right hh ht.le
  have hm : t * min (Small.fullI e u T (Small.correction e)) (Small.fullY e u T) -
      Real.exp (-1)*l ≤ Small.guaranteed e u T l t := by
    rw [Small.guaranteed]
    exact le_min ((sub_le_sub (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le) le_rfl).trans
      (le_max_right _ _))
      ((sub_le_sub (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le) le_rfl).trans
        (le_max_right _ _))
  have hh := (mul_le_mul_of_nonneg_left hm hK).trans_lt h
  linarith only [hh]

theorem chart_tests {removed : Prop} {e a u T l t : ℝ}
    (hn : 0 ≤ e) (he : e ≤ 0.24) (ha : removed → 0 ≤ a) (ht : 0 < t)
    (hu : t ≤ 1/2-e) (hp : 0 < headCoeff * numeric removed e a u T l t) :
    (K:ℝ)*min (Small.factorI e u T) (Small.factorY e u T) < multiplier removed e a ∧
    (K:ℝ)*min (Small.fullI e u T (Small.correction e)) (Small.fullY e u T)*t <
      multiplier removed e a*t+(K:ℝ)*Real.exp (-1)*l := by
  have hh : 0 < numeric removed e a u T l t := by
    by_contra! h
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos head_nn h)
  exact two_tests ((sub_pos.mp ((lt_max_iff.mp hh).resolve_left (lt_irrefl _))).trans_le
    (charge_le hn he ha ht hu)) ht

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.chart_tests
