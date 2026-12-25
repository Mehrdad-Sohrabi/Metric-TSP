import Reservations.ProposalNextJointLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The contact estimate is needed only for prescribed medium pools -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 7200000
set_option maxRecDepth 12500

def JointConstructionPool : Prop :=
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
      (∀ i, 0 < (L.trial i).x) → ∀ full : ∀ R, (L.localPlan R).Full,
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, ∀ hT : Bands.Greedy L.priorityKey T, ∀ W : Realized L T,
        totalScore W hc (m.H s) < (Column.margin:ℝ) + m.D s →
        ∀ p : Fin L.m → ℝ, MediumDirections L p →
        (∀ i, isMedium L i →
          (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i)) →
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
          ∃ B : ExtraAttachments L, B.Valid H ∧
          ∃ surplus : ℝ, 0 ≤ surplus ∧ CreditPlacement rx H far B surplus ∧
          ∀ (C : ChildTrees D) (E : H.plan.Placed C),
          H.LowAdditional C (B.far far) B.inc (B.en rx) (B.pair rx) →
          pairFound L C (B.en rx) (B.pair rx) →
          ReverseCover L C → (∀ j, ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j)) →
          3/2 - tourOpt c < (Column.margin:ℝ) →
          ∃ saving : ℝ,
            (∀ (_ : Exterior.PanelChart.Endpoints) (_ : Exterior.MixedChart.Endpoints),
              L.mixedScore (HeadT1.bestSplit L) + saving/(extCost:ℝ) + (Column.precision:ℝ) ≤
                3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x D.u) ∧
            let measured := (∑ i, Discount.rest rx W (revisedPrice rx H E far B) i) +
              Initial.Access.gross_revisedRemainder hc hx C ht Z B.inc (B.en rx) (B.pair rx) rx
            let credit := Reservations.Directed.childRoom hc L + saving
            Discount.Cutoff.Ledger W hc rx full hT (measured - credit) ∨
              ∀ (_ : Exterior.PanelChart.Endpoints) (_ : Exterior.MixedChart.Endpoints),
                ∃ rebate, HeadRebate hc L ht C
                  (Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) (tourOpt c)) rebate ∧
                min (measured - atSites L (siteMargin L (countedSiteCost L rx p q t l)))
                    (physicalTotal hc hx C ht W rx H E (B.far far) (B.en rx) uniform) -
                  (credit + rebate + surplus) + Discount.Cutoff.earnings rx W ≤ sharedAllowance W hc (m.H s) (m.D s) uniform +
                    shiftRoom (m.H s) (m.D s) (m.residual s) + (extCost:ℝ)*(tourOpt c-uniform)

structure JointSettlementPool : Prop where
  path : PathEstimates
  projection : SignedConstruction
  contacts : JointConstructionPool

end Reservations.Manuscript
