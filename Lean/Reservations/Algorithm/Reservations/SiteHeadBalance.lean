import Reservations.SiteHeadShift
import Reservations.SiteHeadRoom
import Reservations.SiteHeadRates
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One threshold ledger with actual incoming and outgoing site volumes
The total head bound includes every covered direction at the parents,
both types of drop, skipped rates, incoming credits, restoration and
the regional comparison. The payment for special walls is not used.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 4700000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "𝔼" => everyEdge (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C 𝕃 hc ht (T := K₀) 𝕣
local notation "𝔻" => site_secondCost 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣
local notation "𝕏" => totalNeed 𝕟 C 𝕃 hc ht (T := K₀) 𝕣

def siteChargeAt (β : ℝ) : ℝ :=
  siteHeadCharge (s := s) (hs := hs) hc hx ((𝕃).mixedScore 𝕄) 𝕏 β

def removedChange (U : Piece (n+1)) :=
  (gamma:ℝ) * opened C 𝕃 hc 𝕣 U +
    (gamma:ℝ)*rho*(skipped hc (𝔇).u U)*(inbound C U/2)

def siteBalance (β : ℝ) :=
  (∑ P : (𝔇).Region, P.price * siteDelta 𝕟 C 𝕃 hc ht (T := K₀) P) -
  (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x := x) (s := s) (hs := hs) hc U) +
  (∑ U ∈ members c ∩ (𝕃).removals, removedChange hc hx C U) -
  (poleCost:ℝ)*(3/2-β+precision)

theorem site_delta_sum :
    (∑ P : (𝔇).Region, P.price * siteDelta 𝕟 C 𝕃 hc ht (T := K₀) P) =
      HeadPole.headCoeff * (∑ P : (𝔇).Region, P.price*𝔻 P) -
      (𝕃).sumFinal extraHead +
      (∑ P : (𝔇).Region, P.price * HeadT1.priceChange 𝕃 𝕄 P) := by
  unfold Bands.Schedules.sumFinal
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_left_comm HeadPole.headCoeff,← mul_sub,← mul_add]
  rfl

theorem site_charge_bound (β : ℝ) :
    siteChargeAt hc hx C ht β - atSites 𝕃 (memberBill 𝕃) ≤
      siteBalance hc hx C ht β + (R:ℝ)*(𝕃).art := by
  refine (site_account (s := s) (hs := hs) hc hx 𝕏 β).trans ?_
  have h := reached_payment 𝕟 C 𝕃 hc ht (T := K₀) 𝕣
  change _ ≤ HeadPole.headCoeff * ((𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals, skipReturn C hc U) +
      HeadPole.contCoeff * (𝕃).sumFinal shiftPay at h
  unfold siteBalance totalNeed
  rw [site_delta_sum]
  simp only [removedChange,skipReturn,sum_add_distrib,← mul_sum] at h ⊢
  linarith only [h]

theorem site_rows {ε : ℝ} (he : 0 < ε) :
    ∃ tab, SiteNeedOpen hc hx C ht hn2 tab ∧
      ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β ≤ siteChargeAt hc hx C ht β + (gamma:ℝ)*ε := by
  obtain ⟨tab,need,price⟩ := site_head_rows hc hx C ht hn2
    (total_bound 𝕟 C 𝕃 hc ht 𝕣 hn2 ht) he
  exact ⟨tab,need,price _⟩

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.site_charge_bound
#print axioms Reservations.Review.Initial.site_rows
