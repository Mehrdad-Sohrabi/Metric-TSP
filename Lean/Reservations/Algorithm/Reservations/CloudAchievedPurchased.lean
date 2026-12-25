import Reservations.CloudAchievedPayment
import Reservations.CloudAchievedPurchase
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Close the physical comparison with the actual candidate costs.
No comparison with an optimum appears in the tests. -/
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

open Laminar.HeadSite
local notation "raised" => gated hc hx C ht (activeCells) (requestsAt) (ratesAt)
local notation "enabled" => enable hc hx C ht (activeCells) (raised)
local notation "selected" => pick hc hx C ht (activeCells) (raised)
local notation "basePair" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (HeadSite.everyEdge (𝔇) hx) hc ht
  (𝕣) (enabled) (basePair) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "needed" => ChainWalls.limitedAmount 𝕟 C 𝕃 hc ht (le_trans (Nat.le_succ 2) (Nat.succ_le_succ hn))
  ht (𝕣) (policy) (fees) (discounts C (𝕃) (𝕣))

theorem physical_table_cost {y scale : ℝ} (positive : 0 < scale)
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
    (high : uniform ≤ (𝕃).singleExit T₁ i j)
    (mid : Finset (Fin (C.fullPrescription K₀).count))
    {X : Finset C.Edge}
    (disjoint : Disjoint X E.credited) (edges : ∀ a ∈ E.credited, CreditEdge C 𝕃 a)
    (valid : ∀ a ∈ X, CreditEdge C 𝕃 a) (extra : taken ≤ chargedAmount C 𝕃 X)
    (cap : let links := ((C.fullPrescription K₀).withMid mid).links 𝕃 hc ht
      links.path - pathAt hc links W (𝕃).sideCredit uniform ≤
        -((R:ℝ)*(𝕃).art) - atSites 𝕃 (Paths.Global.improvement 𝕃))
    (sep : MiddleSeparates C 𝕃 (K:=K₀) mid)
    (purchases : ∀ ε : ℝ, 0 < ε → ∃ tab : Retention.Table,
      (let links := (C.fullPrescription K₀).links 𝕃 hc ht
       ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
         y ≤ (Retention.term (Retention.net links.ledger.F
           (mergeGap c x K₀ (𝔇).u) links.ledger.fix tab.value) z + (debit:ℝ)) * scale) ∧
      tab.average ≤ ChainWalls.limitedMean 𝕟 C 𝕃 hc ht ht (enabled) (selected)
        (by omega) (discounts C (𝕃) (𝕣)) + ε) :
    y < uniform * scale := by
  have bill := chosen_payment hc hx C ht W rx H E far ha hp hn unit hT hfar full hm hpool hq
    hdir hl hw ws hpos netpay hscore spokes near cross deep shift plain mixed joined ν hν
    measured detect chosen high
  obtain ⟨ε,he,hp'⟩ := table_budget
  have half : (gamma:ℝ)*(ε/2) ≤ (extCost:ℝ)*((precision:ℝ)/2) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp' (by norm_num)
  obtain ⟨tab,buy,price⟩ := purchases (ε/2) (half_pos he)
  have estimate := selected_rebate hc hx C ht (by omega) (enabled) (selected)
    H (ExtraAttachments.far (𝔅) far) (ExtraAttachments.en rx (𝔅)) tab half price
  exact printed_cost (δ:=(precision:ℝ)/2) hc ht W C positive (by omega) unit rx H E tab mid
    disjoint edges valid extra cap (le_of_eq (add_halves _)) sep estimate bill buy

end Reservations.Manuscript
#print axioms Reservations.Manuscript.physical_table_cost
