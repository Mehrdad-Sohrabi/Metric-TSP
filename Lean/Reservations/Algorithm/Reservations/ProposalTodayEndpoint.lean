import Reservations.ProposalTodayDirect
import Reservations.ProposalTodayReceipt
import Reservations.ProposalTodayNet
import Reservations.ProposalTodayOpen
import Reservations.ProposalTodayMiddleActual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Ratio endpoint after paying the selected proposal list

The remaining regional amount consists only of unlisted cells.
The site charges left by the activation calculation occur only at
low sites carrying at least one unassigned end.
-/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 7200000
set_option maxRecDepth 12500

def NetConstruction : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → ∀ rx : RationalData x, (∀ e, 0 < x e) →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    Regional.NoLargeFamily (n+1) c x (Column.margin:ℝ) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := provided D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ i, 0 < (L.trial i).x) → (∀ R, (L.localPlan R).Full) →
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
        totalScore W hc (m.H s) < (Column.margin:ℝ) + m.D s →
        ∀ p : Fin L.m → ℝ, MediumDirections L p →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) →
        ∀ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) →
        ∀ t : Fin L.m → ℝ, HighDirections L t →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) →
        ∀ l : Fin L.m → ℝ, CountDirections L rx l →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
          countedSiteCost L rx p q t l i) →

        ∀ w, WitnessDirections L w → SecondaryPaid L rx w →
        let Z := fundedRequests L p q t l w

        ∀ (far : Fin L.m → ℝ) (H : Z.Selection), FarDirections L far →
          let B := supplement L rx
          ∀ (C : ChildTrees D) (E : H.plan.Placed C),
          H.LowAdditional C (B.far far) B.inc (B.en rx) (B.pair rx) →
          pairFound L C (B.en rx) (B.pair rx) →
          ReverseCover L C → (∀ j, ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j)) →
          ∃ (F : Discount.Cutoff.Receipt rx W (m.H s) (m.D s)) (S R : ConnectorQuote c x),
          F.CaseRequired hc S R H far
            (Initial.Access.openTotal hc hx C ht (extraEnabled L (B.en rx)) (Z.extraAt (B.pair rx) B.inc)
              (rateMap (L:=L) (bonusRate L rx)) + atSites L (Initial.Access.unassignedCost L rx)) (Reservations.Directed.childRoom hc L)


theorem direct_of_receipt (h : ReceiptConstruction) : DirectConstruction := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m
    positive full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
    l hl netpay w hw ws Z far H hfar B C E hadd hpair reversed directions
  obtain ⟨F,S,R,due⟩ := h hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good
    positive full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
    l hl netpay w hw ws far H hfar C E hadd hpair reversed directions
  exact ⟨F,S,R,F.case_required H E hT hfar full hp hq hdir hl hw ws positive due⟩

theorem direct_of_net (h : NetConstruction) : DirectConstruction := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m
    positive full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
    l hl netpay w hw ws Z far H hfar B C E hadd hpair reversed directions
  obtain ⟨F,S,R,due⟩ := h hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good
    positive full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
    l hl netpay w hw ws far H hfar C E hadd hpair reversed directions
  have ok := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) hadd hpair
  have bound := Initial.Access.net_bound rx hc hx C ht
    (p:=p) (q:=q) (t:=t) (l:=l) (w:=w) ok full hq hdir
  exact ⟨F,S,R,F.paid_required_of_le H E hT hfar full hp hq hdir hl hw ws positive bound due⟩

theorem net_integrality_ratio (law : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (path : PathEstimates) (projection : SignedConstruction)
    (contacts : NetConstruction) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 :=
  direct_integrality_ratio law mixed ⟨path,projection,direct_of_net contacts⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.direct_of_receipt
#print axioms Reservations.Manuscript.net_integrality_ratio
