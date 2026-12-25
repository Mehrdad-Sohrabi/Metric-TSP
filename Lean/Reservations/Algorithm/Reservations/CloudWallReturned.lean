import Reservations.CloudWallUnspent
import Reservations.SiteRootReduced
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The additional rebate is carried together with the saved root allowance. -/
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

theorem tariff_reclaimed :
    L.mixedTotal M + Grid.bill hc d.u L.removals (L.atFinal jointDue) +
      L.sumFinal (tailSpare 𝕣) + unspentTotal L M ≤
      (∑ P : d.Region, P.price*tariffBase L M P) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  rw [unspentTotal,Bands.Schedules.mixedTotal,Bands.Schedules.sumFinal,L.atFinal_bill hc,L.final_bill hc,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [unspent,← mul_add,← mul_add,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  linarith only [trade_final L P]

theorem reclaimed_debit (ok : EligibleSplit M) :
    (cQ:ℝ)*L.candidateFee - (extCost:ℝ)*L.mixedScore M +
      (∑ U ∈ members c, gapAt hc L U) +
      Grid.bill hc d.u L.removals (L.atFinal jointDue) + activeGift hc L - L.sumFinal (noFlow 𝕣) + unspentTotal L M ≤
      (∑ P : d.Region, P.price * priceChange L M P) +
      2*(cQ:ℝ)*chargeTotal hc d.u (roots c (Fin.last n)) +
      (Ggap:ℝ)*skippedExcess hc x d.u + atSites L (memberBill L) +
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  rw [change_sum,headCoeff,activeGift]
  linarith only [mixedRoom_grid hc L,tariff_reclaimed hc L M,L.root_split_sum M hc ok,spare_sum hc L]


end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.reclaimed_debit

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 4700000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕄" => HeadT1.bestSplit 𝕃

theorem reclaimed_account (X β : ℝ) :
    siteHeadCharge (s := s) (hs := hs) hc hx ((𝕃).mixedScore 𝕄) X β -
      atSites 𝕃 (memberBill 𝕃) + activeGift hc 𝕃 - (𝕃).sumFinal (noFlow 𝕣) + HeadT1.unspentTotal 𝕃 𝕄 ≤
    (gamma:ℝ) * (X - 2 * chargeTotal hc (𝔇).u (roots c 𝕣) -
        Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣)) +
    (∑ P : (𝔇).Region, P.price * HeadT1.priceChange 𝕃 𝕄 P) -
    ((𝕃).sumFinal extraHead +
      (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x := x) (s := s) (hs := hs) hc U) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals,
        HeadT1.removedGap (skipped hc (𝔇).u U) (Grid.excess x U))) -
    HeadPole.contCoeff * (𝕃).sumFinal shiftPay -
    (HeadPole.headCoeff*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision)) +
    (R:ℝ)*(𝕃).art := by
  have h₁ := reclaimed_debit hc 𝕃 𝕄 (HeadT1.best_ok 𝕃)
  have h₂ := site_room_sum (s := s) (hs := hs) hc hx
  rw [after_sum,chainRoom_total] at h₂
  have h₃ := headRoom_total (s := s) (hs := hs) hc hx
  have h₄ := mixed_head_bill (s := s) (hs := hs) hc hx
  unfold siteHeadCharge HeadPole.headCoeff
  linarith only [h₁,h₂,h₃,h₄]


end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.reclaimed_account
