import Reservations.MixedHeadExact
import Reservations.SiteHeadPrefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The skipped-member allowance in the presence of supplementary pools
Removed members use their gap allowance as well as remaining cells.
This records the allowance without changing how sites were priced.
-/
noncomputable section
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

theorem site_room_sum :
    (𝕃).sumFinal extraHead +
      (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals, ownRoom (x := x) (s := s) (hs := hs) hc U) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals,
        HeadT1.removedGap (skipped hc (𝔇).u U) (Grid.excess x U)) ≤
      ∑ U ∈ members c, afterContinuation (s := s) (hs := hs) hc hx U := by
  have he : (𝕃).sumFinal extraHead =
      Grid.bill hc (𝔇).u (𝕃).removals ((𝕃).atFinal extraHead) :=
    ((𝕃).atFinal_bill hc extraHead).symm
  rw [he,Grid.bill,← sum_add_distrib,Grid.active,sum_filter,← filter_mem_eq_inter,
    sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  by_cases hm : U ∈ (𝕃).removals
  · have ha : U ∉ Grid.active hc (𝔇).u (𝕃).removals := fun h => (mem_filter.mp h).2.1 hm
    simp only [hm,not_true_eq_false,false_and,↓reduceIte,skipDue,HeadT1.capQ,
      or_true,mul_zero,zero_add,afterContinuation,chainRoom,HeadT1.gapAt,ha,sub_zero,le_refl]
  have h := room_at (s := s) (hs := hs) hc hx hU
  rw [ite_eq_right hm,add_zero]
  simpa only [Grid.active,mem_filter,and_iff_right hU] using h

theorem site_account (X β : ℝ) :
    siteHeadCharge (s := s) (hs := hs) hc hx ((𝕃).mixedScore 𝕄) X β -
      atSites 𝕃 (memberBill 𝕃) ≤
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
  have h₁ := HeadT1.mixed_debit hc 𝕃 𝕄 (HeadT1.best_ok 𝕃)
  have h₂ := site_room_sum (s := s) (hs := hs) hc hx
  rw [after_sum,chainRoom_total] at h₂
  have h₃ := headRoom_total (s := s) (hs := hs) hc hx
  have h₄ := mixed_head_bill (s := s) (hs := hs) hc hx
  unfold siteHeadCharge HeadPole.headCoeff
  linarith only [h₁,h₂,h₃,h₄]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.site_account
