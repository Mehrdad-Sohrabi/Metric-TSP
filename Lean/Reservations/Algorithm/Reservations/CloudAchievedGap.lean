import Reservations.CloudAchievedLedger
import Reservations.CloudAchievedBroader
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The placement and regional credits from the same entropy law. The
stop rule of the terminal gain may differ from the one in the placement. -/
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
include ha hp hn unit



local notation "policy" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "leftover" => Initial.Access.siteSlack hc hx C ht (inc) (requestsAt) (ratesAt)
local notation "amount" => fun Q => Initial.Access.LowWalls.thresholdBonus hc hx C ht
  (inc) (requestsAt) (ratesAt) Q (policy)

open Review.Initial.Access.LowWalls Exterior.Proposals Exterior.Trees Exterior.Exchange

local notation "debt" => Initial.Access.regionBalance hc hx C ht (inc) (requestsAt) (ratesAt)

local notation "M" => HeadT1.bestSplit 𝕃
local notation "offset" => Initial.Access.fundedAt hc hx C ht (inc) (requestsAt) (ratesAt)
local notation "surplus" => returnedSurplus hc hx C ht (B.en rx) (requestsAt) (ratesAt)
local notation "raised" => gated hc hx C ht (inc) (requestsAt) (ratesAt)
local notation "enabled" => enable hc hx C ht (inc) (raised)
local notation "selected" => pick hc hx C ht (inc) (raised)
local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (HeadSite.everyEdge (𝔇) hx) hc ht
  (𝕣) (enabled) (policy) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "switch" => ChainWalls.switchMean 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣)
local notation "gain" => terminalGain 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (inc)

theorem selected_reclaimed_gap (rebated : ℝ)
    (far' : Fin (𝕃).m → Piece (n+1) → ℝ)
    (plain : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints)
    {Q : Listing 𝔇} {rows : (𝔇).Region → Finset (HeadTripod.Rows C)}
    (joined : BroadListing hc hx C ht (inc) (requestsAt) (ratesAt) Q rows)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (measured : (∑ P ∈ Q.regions, P.price * score hx ν Q.regions Q.first Q.second Q.inner P) ≤
      3 * (3/2-uniform+(precision:ℝ)))
    {find : List (Exterior.Trees.Edge n) → Option (Exterior.Trees.Edge n)}
    (detect : ∀ μ : TreeDist n (internal x), Detects hn μ find)
    {T₁ : Sample n} {i j : RootLabel n}
    (chosen : (𝕃).singleExit T₁ i j ≤ splitMean hx (fitted hn find) (𝕃).singleExit)
    (high : uniform ≤ (𝕃).singleExit T₁ i j) :
    ∃ b : ℝ, 0 ≤ b ∧
      (𝕃).mixedScore M + ((∑ P, offset P) + b)/(extCost:ℝ) + (Column.precision:ℝ)/2 ≤
        3/2-uniform + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x (𝔇).u ∧
      (∑ P, debt P) + surplus ≤
        (gamma:ℝ)*((∫ t in (0:ℝ)..1, gain (H.stopAt far') (rule) (fees) t) + switch) +
        lowerRemainder hc hx C ht (B.en rx) (requestsAt) (ratesAt) +
        (covered + account - margin₀ - rebated) -
        (physical - rebated) + leftover + b + (poleCost:ℝ)*precision := by
  have valid : rateAllowed (L:=𝕃) (revisedRate (𝕃) rx) := fun i {U} _ => revised_range (𝕃) rx i U
  have ok := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) ha hp
  have rates := rate_allowed _ valid
  have cap := broad_measured_reclaimed_gap hc hx C ht W rx H E far B ha hp rebated joined ν hν measured
  obtain ⟨b,nn,external,h⟩ := selected_reclaimed_residual hc hx C ht H far' (B.en rx) (requestsAt)
    (ratesAt) ok rates joined ν hν plain mixed hn unit detect chosen high
  exact ⟨b,nn,external,by linarith only [cap,h]⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.selected_reclaimed_gap
