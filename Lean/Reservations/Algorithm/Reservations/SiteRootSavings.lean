import Reservations.SiteRootGift
import Reservations.SiteRootPayments
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Aggregate allowance saved on active root members
Only the smaller regional correction is needed at untested regions.
A parent containing the root also has zero continuation traffic.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules Assembly HeadPole HeadT1
open Exterior.Controls.Region (Stage)
open scoped Classical
set_option maxHeartbeats 4300000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)
  (M : d.Region → Stage.Split)
local notation "𝕣" => Fin.last n

def activeGift :=
  (cQ:ℝ)/2*chargeTotal hc d.u (roots c 𝕣) +
    Grid.bill hc d.u L.removals (rootTail x 𝕣)

theorem trade_final (P : d.Region) :
    (Column.cStar:ℝ)*L.childToll true P + (∑ U ∈ (L.localPlan P).final, jointDue P U) +
      (∑ U ∈ (L.localPlan P).final, tailSpare 𝕣 P U) ≤
      ∑ U ∈ (L.localPlan P).final, (Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  refine (add_le_add (add_le_add (toll_mixed_le L P) le_rfl) le_rfl).trans ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  linarith only [root_trade 𝕣 P hx ((L.localPlan P).final_sub hU)]

theorem tariff_saved :
    L.mixedTotal M + Grid.bill hc d.u L.removals (L.atFinal jointDue) +
      L.sumFinal (tailSpare 𝕣) ≤
      (∑ P : d.Region, P.price*tariffBase L M P) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  rw [Bands.Schedules.mixedTotal,Bands.Schedules.sumFinal,L.atFinal_bill hc,L.final_bill hc,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  linarith only [tariff_penalty L M P,trade_final L P]

theorem spare_sum :
    L.sumFinal (tailSpare 𝕣) =
      Grid.bill hc d.u L.removals (rootTail x 𝕣) - L.sumFinal (noFlow 𝕣) := by
  rw [L.final_bill hc]
  simp only [Bands.Schedules.sumFinal,tailSpare,sum_sub_distrib,mul_sub]
theorem saved_debit (ok : EligibleSplit M) :
    (cQ:ℝ)*L.candidateFee - (extCost:ℝ)*L.mixedScore M +
      (∑ U ∈ members c, gapAt hc L U) +
      Grid.bill hc d.u L.removals (L.atFinal jointDue) + activeGift hc L - L.sumFinal (noFlow 𝕣) ≤
      (∑ P : d.Region, P.price * priceChange L M P) +
      2*(cQ:ℝ)*chargeTotal hc d.u (roots c (Fin.last n)) +
      (Ggap:ℝ)*skippedExcess hc x d.u + atSites L (memberBill L) +
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  rw [change_sum,headCoeff,activeGift]
  linarith only [mixedRoom_grid hc L,tariff_saved hc L M,L.root_split_sum M hc ok,spare_sum hc L]


end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.saved_debit
