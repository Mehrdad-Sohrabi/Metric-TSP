import Reservations.WallChainGrossAccount
import Reservations.ProposalNextJointLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! At the target the actual placement still receives the full
discounted continuation credit and the growth of the pole term.
The path debit is bounded directly at that same target. -/

noncomputable section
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
local notation "extraPrice" => Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx)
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
include ha hp


theorem physical_paid_extra :
    physical + (gamma:ℝ)*extra + recovery + (poleCost:ℝ)*(tourOpt c - uniform) ≤
      covered + account - margin₀ := by
  let bonus := fun i => lowBonus (revisedRate (𝕃) rx) (Z) B.inc (B.pair rx) i ((𝕃).U i) +
      lowBonus (revisedRate (𝕃) rx) (Z) B.inc (B.pair rx) i ((𝕃).V i)
  let net := fun i => H.enabledNet (B.far far) (B.en rx) (fun j U => B.inc j U + B.pair rx j U) i -
      bonus i - H.lowRefund (B.far far) (B.en rx) i
  have balance := Initial.Access.gross_revised_pair_with_walls hc hx C ht H
    (B.far far) B.inc (B.en rx) (B.pair rx) rx ha hp bonus (fun _ => le_refl _)
  have paid : (extraPrice (tourOpt c) + (gamma:ℝ)*extra + recovery) - atSites (𝕃) (memberBill (𝕃)) ≤
      account + atSites (𝕃) net + (R:ℝ)*(𝕃).art := by
    linarith only [balance]
  have lim : pathDebit hc ht W C uniform ≤ -((R:ℝ)*(𝕃).art) := min_le_left _ _
  have actual := physical_le_gross W H E rx (net:=net) (price:=(sites)) lim paid
  have eq : extraPrice uniform + (poleCost:ℝ)*(tourOpt c - uniform) = extraPrice (tourOpt c) := by
    unfold Initial.Access.extraCharge Initial.Access.retainedCharge siteHeadCharge
    ring
  refine le_trans ?_ actual
  unfold physicalTotal
  linarith only [eq]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.physical_paid_extra
