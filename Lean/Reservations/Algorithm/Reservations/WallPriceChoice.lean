import Reservations.WallChainResidual
import Reservations.WallPremiumResidual
import Reservations.WallChainPhysical
import Reservations.WallLowBonus
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each comparison uses the same incoming credit and the same retention policy.
For the chain comparison, the direct saving pays for the continuing directions.
The two other comparisons can use the entire direct saving. -/
noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) hx
variable {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
  (H : Z.Selection) (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
  (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)

open Review.Initial.Access
variable (m a : Piece (n+1) → ℝ)
local notation "onCell" => extraEnabled (𝕃) en
local notation "raised" => Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht (onCell) m a
local notation "due" => regionBalance hc hx C ht (onCell) m a
local notation "excessPrice" => ChainWalls.paidExtra (T:=K₀) 𝕟 C (𝕃) hc ht (onCell)

/-- In the chain estimate deduct only its own continuation cost from
the measured gap. The other two estimates use the entire gap. -/
def wallCost (gap : ℝ) :=
  let left := screenedRemainder hc hx C ht en m a
  let award := returnedSurplus hc hx C ht en m a
  min (left + wallOverhead hc hx C ht H far en m a - securedReturns hc hx C ht en m a - gap)
    (min (left + outstandingOverhead hc hx C ht H far en m a - award - gap)
      (left + chainOverhead hc hx C ht H far en m a - award - (gap - (gamma:ℝ)*excessPrice)))

theorem wall_cost_le
    (ok : Laminar.HeadSite.Access.FinalCredit C (𝕃) m (onCell))
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (gap : ℝ) :
    (∑ P, due P) - wallSaving hc hx C ht hn2 H far en (raised) - gap ≤
      wallCost hc hx C ht H far en m a gap := by
  refine le_min (sub_le_sub (wall_residual hc hx C ht hn2 H far en m a ok ha) le_rfl)
    (le_min (sub_le_sub (wall_premium_residual hc hx C ht hn2 H far en m a ok ha) le_rfl) ?_)
  linarith only [wall_chain_residual hc hx C ht hn2 H far en m a ok ha]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.wall_cost_le

namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 2700000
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
include ha hp hn unit



local notation "policy" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "leftover" => Initial.Access.siteSlack hc hx C ht (inc) (requestsAt) (ratesAt)
local notation "amount" => fun Q => Initial.Access.LowWalls.thresholdBonus hc hx C ht
  (inc) (requestsAt) (ratesAt) Q (policy)

theorem placement_gap (rebated : ℝ) :
    (gamma:ℝ)*extra + (poleCost:ℝ)*(tourOpt c - uniform) +
      (∑ Q : (𝔇).Region, Q.price * (amount) Q) ≤
      (covered + account - margin₀ - rebated) -
        min (covered + account - margin₀ - rebated) (physical - rebated) + leftover := by
  have valid : rateAllowed (L:=𝕃) (revisedRate (𝕃) rx) := fun i {U} _ => revised_range (𝕃) rx i U
  have cap : (∑ Q : (𝔇).Region, Q.price * (amount) Q) ≤ recovery + leftover := by
    have h := Initial.Access.LowWalls.threshold_saving hc hx C ht (inc) (requestsAt) (ratesAt) (policy)
      (H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) ha hp)
      (rate_allowed _ valid) (fun U hm => revised_column (𝕃) rx hm) hn unit
    unfold Initial.Access.listingSlack Initial.Access.siteSlack
    linarith only [h]
  linarith only [physical_paid_extra hc hx C ht W rx H E far B ha hp,cap,
    min_le_right (covered + account - margin₀ - rebated) (physical - rebated)]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.placement_gap
