import Reservations.MixedHeadMiddle
import Reservations.SiteParentCases
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Middle-excess target charges away from the two-pole exception

Apply the selective 0.167 and 0.074 bounds to the actual rows after
the first drop. This eliminates the one-child and many-child regimes
without any assumptions about splits or additional retention.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open Exterior.Controls.Region (surcharge_cases surcharge_bounds)
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

def targetPrice (z : ℝ) :=
  if 0.335 < z ∧ z < 0.50 then 0.167*min z 0.37
  else if 0.50 ≤ z ∧ z ≤ 0.53 then 0.074*min z 0.37 else 0

theorem targetPrice_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ targetPrice z := by
  have h := le_min hz (by norm_num : (0:ℝ) ≤ 0.37)
  unfold targetPrice;split_ifs <;> positivity

theorem surcharge_price {z : ℝ} (hz : 0 ≤ z) :
    (cStar:ℝ)*Exterior.Controls.Region.surcharge z ≤ headCoeff*targetPrice z := by
  have h := le_min hz (by norm_num : (0:ℝ) ≤ 0.37)
  have h₁ := Grid.sc_le (by decide +kernel :
    cStar*(339/10000) ≤ mu*gamma*(167/1000))
  have h₂ := Grid.sc_le (by decide +kernel :
    cStar*(15/1000) ≤ mu*gamma*(74/1000))
  push_cast at h₁ h₂
  rw [surcharge_cases,targetPrice]
  unfold headCoeff
  split
  · linarith only [mul_le_mul_of_nonneg_right h₁ h]
  split
  · linarith only [mul_le_mul_of_nonneg_right h₂ h]
  rw [mul_zero,mul_zero]

theorem target_linear {z : ℝ} (hz : 0 ≤ z) : targetPrice z ≤ 0.167*z := by
  have h := min_le_left z (0.37:ℝ)
  unfold targetPrice;split_ifs <;> linarith only [h,hz]

theorem target_cap (z : ℝ) : targetPrice z ≤ 0.167*0.37 := by
  have h := min_le_right z (0.37:ℝ)
  unfold targetPrice;split_ifs <;> linarith only [h]

theorem target_pole {z : ℝ} (hz : 1/2 ≤ z) : targetPrice z ≤ 0.074*0.37 := by
  have h := min_le_right z (0.37:ℝ)
  rw [targetPrice,ite_eq_right (fun h' => by linarith only [hz,h'.2])]
  split <;> linarith only [h]

theorem target_off {z : ℝ} (hz : 0.53 < z) : targetPrice z = 0 := by
  rw [targetPrice,ite_eq_right (fun h' => by linarith only [hz,h'.2]),
    ite_eq_right (fun h' => hz.not_ge h'.2)]

variable {I V : Type*} (D : Cell I V)

def targetCost := ∑ v ∈ D.rem, targetPrice (D.b v)

theorem target_sum {S : Finset V} (hs : S ⊆ D.rem) :
    (∑ v ∈ S, targetPrice (D.b v)) ≤ 0.167*∑ v ∈ S, D.b v := by
  rw [mul_sum]
  exact sum_le_sum fun _ h => target_linear (D.b_nn (hs h))

theorem target_total : D.targetCost ≤ 0.167*(2+D.e) :=
  (D.target_sum le_rfl).trans (mul_le_mul_of_nonneg_left D.cut (by norm_num))

theorem target_many (hk : 4 ≤ D.large.card) : D.targetCost ≤ 0.167*(2+D.e)-0.186 := by
  have h₁ : ∑ v ∈ D.large, (targetPrice (D.b v) + 0.0465) ≤
      0.167*∑ v ∈ D.large, D.b v := by
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have h := (mem_filter.mp hv).2
    linarith only [h,target_pole h]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  have h₂ := D.target_sum (sdiff_subset (s:=D.rem) (t:=D.large))
  have h₃ : (4:ℝ) ≤ D.large.card := by exact_mod_cast hk
  have h₄ := D.cut
  rw [← sum_sdiff D.large_sub] at h₄
  rw [targetCost,← sum_sdiff D.large_sub]
  linarith only [h₁,h₂,h₃,h₄]

def allowance (e : ℝ) := 1.5*e - (0.009+0.05*(e-0.282))

theorem target_small (hl : (y:ℝ) < D.e) (hk : D.large.card ≤ 1) :
    D.loss-D.debit+D.targetCost ≤ allowance D.e := by
  have h : (0.282:ℝ) < D.e := (by norm_num [y] : (0.282:ℝ) < y).trans hl
  rw [allowance]
  linarith only [h,D.small hk,D.target_total]

theorem target_four (hu : D.e < 0.4) (hk : 4 ≤ D.large.card) :
    D.loss-D.debit+D.targetCost ≤ allowance D.e := by
  rw [allowance]
  linarith only [hu,D.many hk,D.target_many hk]

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.surcharge_price
#print axioms Reservations.Laminar.HeadTripod.Cell.target_small
#print axioms Reservations.Laminar.HeadTripod.Cell.target_four
