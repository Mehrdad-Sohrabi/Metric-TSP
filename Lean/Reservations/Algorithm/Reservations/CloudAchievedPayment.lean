import Reservations.CloudRestoreOpen
import Reservations.CloudAchievedGap
import Reservations.CloudAchievedSource
import Reservations.CloudAchievedOffset
import Reservations.CloudJointReclaimed
import Reservations.CloudGuide
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The charged physical offer uses the actual proposed policy and
direct prices, with a separate half of the precision for each sample. -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
set_option Elab.async false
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
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "Z" => fundedRequests (𝕃) p q t l w
local notation "sites" => countedSiteCost (𝕃) rx p q t l
local notation "𝔅" => Cheap.plan 𝕃 rx
local notation "physical" => physicalTotal hc hx C ht W rx H E (ExtraAttachments.far (𝔅) far) (ExtraAttachments.en rx (𝔅)) uniform
local notation "activeCells" => extraEnabled (𝕃) (ExtraAttachments.en rx (𝔅))
local notation "requestsAt" => SiteRequests.extraAt (ExtraAttachments.pair rx (𝔅)) (Z) (ExtraAttachments.inc (𝔅))
local notation "ratesAt" => rateMap (L:=𝕃) (revisedRate (𝕃) rx)

variable (ha : H.LowAdditional C (ExtraAttachments.far (Reservations.Assembly.Cheap.plan (provided (ProjectionBound.band c x s hs) hx) rx) far) (ExtraAttachments.inc (Reservations.Assembly.Cheap.plan (provided (ProjectionBound.band c x s hs) hx) rx)) (ExtraAttachments.en rx (Reservations.Assembly.Cheap.plan (provided (ProjectionBound.band c x s hs) hx) rx)) (ExtraAttachments.pair rx (Reservations.Assembly.Cheap.plan (provided (ProjectionBound.band c x s hs) hx) rx)))
    (hp : pairFound (provided (ProjectionBound.band c x s hs) hx) C (ExtraAttachments.en rx (Reservations.Assembly.Cheap.plan (provided (ProjectionBound.band c x s hs) hx) rx)) (ExtraAttachments.pair rx (Reservations.Assembly.Cheap.plan (provided (ProjectionBound.band c x s hs) hx) rx)))
    (hn : 2 ≤ n) (unit : lpCost c x = 1)
include ha hp hn unit



open Review.Initial.Access.LowWalls Exterior.Proposals Exterior.Trees Exterior.Exchange
open Discount.Cutoff Spokes Sparse.Shore
local notation "due" => Initial.Access.adjustedDue rx hx C H E W far
local notation "mate" => SiteRequests.Selection.mateFee H C (ExtraAttachments.far (𝔅) far) (ExtraAttachments.en rx (𝔅))
local notation "taken" => (∑ i, Cheap.take 𝕃 i)
local notation "selectedGain" => gatedGain hc hx C ht H (openDirection H) (ExtraAttachments.en rx (𝔅)) (requestsAt) (ratesAt)

theorem chosen_payment
    (hT : Bands.Greedy (𝕃).priorityKey T)
    (hfar : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hm : MediumDirections 𝕃 p)
    (hpool : ∀ i, isMedium 𝕃 i →
      ((𝕃).localPlan ((𝕃).site i)).mediumPool ((𝕃).step i) (smallerEnd 𝕃 i) (p i))
    (hq : LowDirections 𝕃 rx q) (hdir : HighDirections 𝕃 t)
    (hl : CountDirections 𝕃 rx l) (hw : WitnessDirections 𝕃 w) (ws : SecondaryPaid 𝕃 rx w)

    (hpos : ∀ i, 0 < ((𝕃).trial i).x)
    (netpay : ∀ i, siteCharge 𝕃 (𝕃).sideCredit i + memberBill 𝕃 i -
      Paths.Global.improvement 𝕃 i ≤ (sites) i)
    (hscore : let g := metricData (by omega) hc hx unit ht
      totalScore W hc (g.H (𝔇).u) ≤ 3/2 + g.D (𝔇).u - uniform)
    (spokes : let g := metricData (by omega) hc hx unit ht
      uniform ≤ mateTest W hc rx (due) (g.H (𝔇).u) (g.D (𝔇).u))
    (near : uniform ≤ markerCost W (due))
    (cross : uniform ≤ bridgeCost W (due))
    (deep : uniform ≤ spineCost W (due))
    (shift : let g := metricData (by omega) hc hx unit ht
      0 ≤ shiftRoom (g.H (𝔇).u) (g.D (𝔇).u) (g.residual (𝔇).u))
    (plain : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints)
    {Q : Listing 𝔇} {rows : (𝔇).Region → Finset (HeadTripod.Rows C)}
    (joined : BroadListing hc hx C ht (activeCells) (requestsAt) (ratesAt) Q rows)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (measured : (∑ P ∈ Q.regions, P.price * score hx ν Q.regions Q.first Q.second Q.inner P) ≤
      3 * (3/2-uniform+(precision:ℝ)))
    {find : List (Exterior.Trees.Edge n) → Option (Exterior.Trees.Edge n)}
    (detect : ∀ μ : TreeDist n (internal x), Detects hn μ find)
    {T₁ : Sample n} {i j : RootLabel n}
    (chosen : (𝕃).singleExit T₁ i j ≤ splitMean hx (fitted hn find) (𝕃).singleExit)
    (high : uniform ≤ (𝕃).singleExit T₁ i j) :
    let g := metricData (by omega) hc hx unit ht
    physical - taken - (extCost:ℝ)*((precision:ℝ)/2) -
      ((gamma:ℝ)*selectedGain - atSites 𝕃 (mate)) -
      (Reservations.Directed.childRoom hc 𝕃 + exteriorCredit 𝕃 uniform) + earnings rx W ≤
      sharedAllowance W hc (g.H (𝔇).u) (g.D (𝔇).u) uniform +
        shiftRoom (g.H (𝔇).u) (g.D (𝔇).u) (g.residual (𝔇).u) := by
  have pr := Initial.Access.actual_prices rx hc hx C H E W hT hfar full hm hpool hq hdir hl hw ws
    ha hp hpos netpay
  have valid : rateAllowed (L:=𝕃) (revisedRate (𝕃) rx) := fun i {U} _ => revised_range (𝕃) rx i U
  have ok : FinalCredit C 𝕃 (requestsAt) (activeCells) := by
    exact H.extra_valid (ExtraAttachments.en rx (𝔅)) (ExtraAttachments.pair rx (𝔅))
      (ExtraAttachments.inc (𝔅)) (ExtraAttachments.far (𝔅) far) ha hp
  have increase := Initial.Access.adjusted_with_mate rx hc hx C H E W hT hfar full
    hm hpool hq hdir hl hw ws ok hpos netpay
  have cash := returnedSurplus_nn hc hx C ht (ExtraAttachments.en rx (𝔅)) (requestsAt) (ratesAt) ok (rate_allowed _ valid)
  have room := (lower_nonpos hc hx C ht (ExtraAttachments.en rx (𝔅)) (requestsAt) (ratesAt)).trans cash
  have off := ChainWalls.switch_free (Nat.succ_pos n) C hc ht (T:=K₀) (Fin.last n) (hx:=hx)
  obtain ⟨b,_,ext,limit⟩ := selected_reclaimed_gap hc hx C ht W rx H E far (𝔅) ha hp hn unit
    taken (openDirection H) plain mixed joined ν hν measured detect chosen high
  exact paid_at_target W hc rx hn unit ht hT full pr hscore spokes near cross deep shift increase
    (Initial.Access.adjusted_balance_exact rx hc hx C ht H E W far)
    (release_remainder limit off room) (half_exterior 𝕃 ext)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.chosen_payment
