import Reservations.CloudWallReclaimed
import Reservations.CloudAchievedBroad
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Combine the measured proposal score with the actual physical bill.
The difference between the two prices cancels identically. We use
the direct charge on both branches and need no comparison between
the tariff and the achieved cost. -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) {T : Finset (Label (n+1))}
    (W : Realized (provided (ProjectionBound.band c x s hs) hx) T)
    (rx : RationalData x)
    {p : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
    {q : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ}
    {t l w : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
    (H : (fundedRequests (provided (ProjectionBound.band c x s hs) hx) p q t l w).Selection)
    (E : H.plan.Placed C)
    (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ)
    (B : ExtraAttachments (provided (ProjectionBound.band c x s hs) hx))
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "Z" => fundedRequests (𝕃) p q t l w
local notation "sites" => countedSiteCost (𝕃) rx p q t l
local notation "physical" => physicalTotal hc hx C ht W rx H E (B.far far) (B.en rx) uniform
local notation "price" => Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx)
local notation "inc" => extraEnabled (𝕃) (B.en rx)
local notation "extra" => ChainWalls.paidExtra (T:=K₀) 𝕟 C (𝕃) hc ht (inc)
local notation "requestsAt" => SiteRequests.extraAt (B.pair rx) (Z) B.inc
local notation "ratesAt" => rateMap (L:=𝕃) (revisedRate (𝕃) rx)
local notation "recovery" => Initial.Access.listingSlack hc hx C ht (inc) (requestsAt) (ratesAt)
local notation "account" => Initial.Access.gross_revisedRemainder hc hx C ht (Z) B.inc (B.en rx) (B.pair rx) rx
local notation "covered" => (∑ i, Discount.rest rx W (revisedPrice rx H E far B) i)
local notation "margin₀" => atSites (𝕃) (siteMargin (𝕃) (sites))

variable (ha : H.LowAdditional C (B.far far) B.inc (B.en rx) (B.pair rx))
    (hp : pairFound (provided (ProjectionBound.band c x s hs) hx) C (B.en rx) (B.pair rx))
    (hn : 2 ≤ n) (unit : lpCost c x = 1)
include ha hp



local notation "policy" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "leftover" => Initial.Access.siteSlack hc hx C ht (inc) (requestsAt) (ratesAt)
local notation "amount" => fun Q => Initial.Access.LowWalls.thresholdBonus hc hx C ht
  (inc) (requestsAt) (ratesAt) Q (policy)

open Review.Initial.Access.LowWalls Exterior.Proposals Exterior.Trees Exterior.Exchange

theorem broad_measured_reclaimed_gap (rebated : ℝ)
    {Q : Listing 𝔇} {rows : (𝔇).Region → Finset (HeadTripod.Rows C)}
    (joined : BroadListing hc hx C ht (inc) (requestsAt) (ratesAt) Q rows)
    (ν : TreeDist n (internal x)) (entropy : IsMaxEntropyLimit ν)
    (measured : (∑ P ∈ Q.regions, P.price * score hx ν Q.regions Q.first Q.second Q.inner P) ≤
      3 * (3/2-uniform+(precision:ℝ))) :
    (gamma:ℝ)*extra +
      (∑ P : (𝔇).Region, P.price * (amount) P) +
      middleTotal hc hx C ht (inc) (requestsAt) (ratesAt) Q ν + HeadT1.unspentTotal 𝕃 (HeadT1.bestSplit 𝕃) ≤
      (covered + account - margin₀ - rebated) -
        (physical - rebated) + leftover + (poleCost:ℝ)*precision := by
  have valid : rateAllowed (L:=𝕃) (revisedRate (𝕃) rx) := fun i {U} _ => revised_range (𝕃) rx i U
  have cap : (∑ P : (𝔇).Region, P.price * (amount) P) +
      middleTotal hc hx C ht (inc) (requestsAt) (ratesAt) Q ν ≤ recovery + (poleCost:ℝ)*(tourOpt c - uniform) + leftover + (poleCost:ℝ)*precision := by
    have h := broad_measured_joint_saving hc hx C ht (inc) (requestsAt) (ratesAt) joined ν
      (H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) ha hp)
      (rate_allowed _ valid) (fun U hm => revised_column (𝕃) rx hm) entropy measured
    unfold Initial.Access.listingSlack Initial.Access.siteSlack
    unfold Initial.Access.grossBalance at h ⊢
    linarith only [h]
  linarith only [physical_reclaimed hc hx C ht W rx H E far B ha hp,cap]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.broad_measured_reclaimed_gap
