import Reservations.WallChainPayment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! No new surcharge remains in the regional ledger after
retaining the physically discounted chain comparison. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access
open Laminar.HeadSite (everyEdge siteWeights site_secondCost siteDelta activeGift neutral)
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
variable (en stop : Piece (n+1) → Prop)
local notation "𝕏" => Reservations.Laminar.HeadSite.Access.retainedNeed 𝕟 C 𝕃 hc ht (T := K₀) 𝕣 en stop

theorem retained_price_with_walls (β : ℝ) :
    retainedCharge hc hx C ht en stop β - atSites 𝕃 (memberBill 𝕃) + activeGift hc 𝕃 +
      (gamma:ℝ)*ChainWalls.paidExtra (T:=K₀) 𝕟 C 𝕃 hc ht en ≤
      retainedBalance hc hx C ht en stop β + (R:ℝ)*(𝕃).art := by
  have h₀ := saved_account (s := s) (hs := hs) hc hx 𝕏 β
  have h := ChainWalls.adjusted_payment 𝕟 C 𝕃 hc ht (T := K₀) en
  change _ ≤ HeadPole.headCoeff * ((𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals, routedReturn 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en U) +
      HeadPole.contCoeff * (𝕃).sumFinal shiftPay at h
  unfold retainedCharge retainedBalance
  unfold Reservations.Laminar.HeadSite.Access.retainedNeed at h₀ ⊢
  rw [site_delta_sum]
  simp only [retainedChange,routedReturn,sum_add_distrib,← mul_sum] at h h₀ ⊢
  linarith only [h,h₀]


end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.retained_price_with_walls
