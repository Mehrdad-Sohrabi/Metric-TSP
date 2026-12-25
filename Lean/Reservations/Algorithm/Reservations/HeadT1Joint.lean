import Reservations.HeadJointChild
import Reservations.HeadJointTolls
import Reservations.HeadExterior
import Reservations.PathChild

/-!
# Summing Lemma head:joint on remaining children
The actual nonmixed candidate deductions are paid first. The remaining
joint allowance pays the path term, supplementary heads, continuation
and savings. Prices are the parent prices of the schedule.
-/
noncomputable section
namespace Reservations.HeadPole
open Finset TSPGap RecursiveTSP Exterior.Controls.Region
open Bands.Region.Schedule
open scoped Classical
set_option maxHeartbeats 3000000

theorem mixed_nonneg (r b : ℝ) : 0 ≤ mixed r b := by
  unfold mixed
  split
  · exact mul_nonneg (by norm_num) (le_max_left _ _)
  exact le_rfl

theorem deductions_nonneg {r : ℝ} (hr : 0 ≤ r) (b : ℝ) : 0 ≤ deductions r b := by
  unfold deductions
  split
  · exact add_nonneg (surcharge_nn hr b) (mixed_nonneg r b)
  exact le_rfl

theorem cQ_le_star : (Column.cQ:ℝ) ≤ (Column.cStar:ℝ) := by
  exact_mod_cast (show Column.cQ ≤ Column.cStar by decide +kernel)

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)

theorem smallPart_le_deductions :
    (Column.cQ:ℝ)*L.smallPart P ≤ ∑ U ∈ (L.localPlan P).final,
      (Column.cStar:ℝ) * deductions (Grid.excess x U) (P.outer U) := by
  have hn : ∀ U ∈ (L.localPlan P).final, 0 ≤ Grid.excess x U := by
    intro U hU
    have hu := (L.localPlan P).final_sub hU
    rw [child_excess_eq P hu]
    exact P.child_excess hx hu
  have hd : ∀ U ∈ (L.localPlan P).final,
      0 ≤ (Column.cStar:ℝ) * deductions (Grid.excess x U) (P.outer U) :=
    fun U hU => mul_nonneg toll_nn (deductions_nonneg (hn U hU) _)
  unfold Bands.Schedules.smallPart
  split
  · rw [mul_sum]
    have hs : (L.localPlan P).candidates ⊆ (L.localPlan P).final := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun U hU _ => hd U hU))
    refine sum_le_sum fun U hU => ?_
    have hb : P.outer U < 1 := (mem_filter.mp hU).2.2.2
    have he : min s0 (2.5*(1-P.outer U))*min (Grid.excess x U) (Column.fixed:ℝ)/2 =
        surcharge (Grid.excess x U) (P.outer U) := by
      unfold surcharge unused slope s0
      rw [phi_eq,max_eq_right (sub_nonneg.mpr hb.le)]
    rw [he,deductions,ite_eq_left (L.candidate_small P hU)]
    exact (mul_le_mul_of_nonneg_right cQ_le_star (surcharge_nn (hn U (hs hU)) _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mixed_nonneg _ _)) toll_nn)
  · rw [mul_zero]
    exact sum_nonneg hd

def jointDue (U : Finset (Fin (n+1))) : ℝ :=
  let e := Grid.excess x P.P
  let r := Grid.excess x U
  let b := P.outer U
  (Column.R:ℝ) * (allowance P U - reserveFee P U) +
    headCoeff * supplement e r b (articulation P U) * Child.distribution e +
    contCoeff*b*Child.distribution (min e r) + saved r b

theorem smallPart_joint :
    (Column.cQ:ℝ)*L.smallPart P + ∑ U ∈ (L.localPlan P).final, jointDue P U ≤
      ∑ U ∈ (L.localPlan P).final, Child.joint (Grid.excess x U) := by
  refine (add_le_add (smallPart_le_deductions L P) le_rfl).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  have h := child_joint P hx ((L.localPlan P).final_sub hU)
  unfold nonpath at h
  unfold jointDue
  dsimp only at h ⊢
  linarith only [h]

/-- All candidate deductions in the actual §8 charge and the amounts
still available for other costs, summed once per remaining child. -/
theorem schedule_joint (hc : IsMetric c) :
    (Column.cQ:ℝ)*(∑ P : d.Region, P.price*L.smallPart P) +
      (∑ P : d.Region, P.price*∑ U ∈ (L.localPlan P).final, jointDue P U) ≤
      Grid.bill hc d.u L.removals (fun U => Child.joint (Grid.excess x U)) := by
  rw [L.final_bill hc,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (smallPart_joint L R) (d.positive R.level).le

end Reservations.HeadPole
