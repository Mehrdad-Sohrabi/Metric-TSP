import Reservations.MixedHeadMiddle
import Reservations.SiteRootClear
import Reservations.SiteHeadShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Root reserve for surviving children
A proper untested root with excess below two needs at most
three additional units for the component comparison. At larger
excess its plain bill alone pays for the component. The saved
unit is transferred to arrival price by the exact grid account.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region

theorem phi_ge_half {e : ℝ} (he : 0 ≤ e) : e/2 ≤ phiBill e := by
  by_cases h : e ≤ 0.020
  · exact bill_half he h
  have hv : e/2 ≤ φ*e := by norm_num [φ]; linarith only [he]
  rw [phiBill,ite_eq_right h]
  split
  · exact hv
  split
  · exact hv.trans (le_max_left _ _)
  split
  · exact hv.trans (le_max_left _ _)
  linarith only [he]

end Reservations.Exterior.Controls.Region

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx) (M : Region d → Stage.Split)

theorem root_untested (R : Region d) (h : ¬ eligibleRegion R) :
    (H.localPlan R).componentFee ≤ H.paperBill R + 1.5*Grid.rootFee (Fin.last n) R.P := by
  have hpay := H.component_le R
  rw [paperBill,childToll,ite_eq_right h,add_zero]
  by_cases hu : R.P = univ
  · have h0 : cutSum x univ = 0 := by
      have hem : cutEdges (univ : Finset (Fin (n+1))) = ∅ := by
        ext e; induction e using Sym2.inductionOn with
        | _ u v => simp [mem_cutEdges_pair]
      simp [cutSum,hem]
    rw [hu,h0] at hpay
    simpa [hu,Grid.excess,Grid.rootFee,phiBill_at_zero] using hpay
  have hh : 0 ≤ Grid.excess x R.P := by
    rw [Grid.excess,ite_eq_right hu]
    exact sub_nonneg.mpr (hx.2.2 _ R.upper.nonempty hu)
  have he : 2+Grid.excess x R.P = cutSum x R.P := by
    rw [Grid.excess,ite_eq_right hu]
    ring
  by_cases ha : 2 ≤ Grid.excess x R.P
  · rw [bill_full ha,he]
    exact hpay.trans (le_add_of_nonneg_right
      (by unfold Grid.rootFee; split <;> norm_num))
  have hr : Fin.last n ∈ R.P := by
    by_contra ho
    exact h ⟨ho,lt_of_not_ge ha⟩
  rw [Grid.rootFee,ite_eq_left (show Fin.last n ∈ R.P ∧ R.P ≠ univ from ⟨hr,hu⟩)]
  linarith only [he,phi_ge_half hh,ha,hpay]

theorem root_split_local (ok : EligibleSplit M) (R : Region d) :
    (Column.cQ:ℝ)*(R.price*(H.localPlan R).componentFee) +
      (Column.mu:ℝ)*Column.gamma*((M R).fraction * R.price * H.outsideD R) ≤
      (Column.extCost:ℝ)*H.mixedAward M R + R.price*H.splitBill M R +
      (1.5*(Column.cQ:ℝ))*(R.price*Grid.rootFee (Fin.last n) R.P) := by
  have hs : 0 < R.price := d.positive _
  by_cases h : eligibleRegion R
  · have hext : 0 < (Column.extCost:ℝ) := by
      exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
    rw [mixedAward,ite_eq_left h,Grid.rootFee,ite_eq_right (fun hv => h.1 hv.1),splitDemand]
    exact le_of_eq (by field_simp; ring)
  · have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.root_untested R h) hs.le) hq
    rw [mixedAward,ite_eq_right h,splitBill,(ok R).2 h]
    dsimp only [Stage.Split.fraction,Stage.Split.penalty]
    unfold paperBill at hh
    linarith only [hh]

theorem root_split_sum (hc : IsMetric c) (ok : EligibleSplit M) :
    (Column.cQ:ℝ)*H.candidateFee + (Column.mu:ℝ)*Column.gamma*H.mixedOutside M ≤
      (Column.extCost:ℝ)*H.mixedScore M + H.mixedTotal M +
      (1.5*(Column.cQ:ℝ))*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n)) := by
  have hr := mul_le_mul_of_nonneg_left (Grid.sum_rootFee hc (Fin.last n) d)
    (by norm_num [Column.cQ] : 0 ≤ 1.5*(Column.cQ:ℝ))
  refine le_trans ?_ (add_le_add_right hr _)
  rw [candidateFee,mixedOutside,mixedScore,mixedTotal,mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun R _ => H.root_split_local M ok R


end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.root_split_sum
