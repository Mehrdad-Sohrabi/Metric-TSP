import Reservations.ProposalNextNarrow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The only remaining site and head charges in the comparison -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 370000
set_option maxRecDepth 10800

def NarrowConstruction : Prop :=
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

          let outstanding := Initial.Access.narrowTotal hc hx C ht (extraEnabled L (B.en rx))
            (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx))
          Remaining W rx H far full hc hT outstanding (Reservations.Directed.childRoom hc L)

theorem joint_of_narrow (pay : NarrowConstruction) : JointConstruction := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m hpos full
    test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay l hl netpay
    w hw ws Z far H hfar
  let B := supplement L rx
  have validB : B.Valid H := supplement_valid H hq hw
  refine ⟨B,validB,0,le_rfl,placement_zero H hfar hdir hl hw B validB,?_⟩
  intro C E hadd hpair reversed directions _low
  have hP :=
    pay hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good hpos full test middle direct
      fee site T hT W small p hp sitepay q hq lowpay t hdir highpay l hl netpay w hw ws far H hfar
      C E hadd hpair reversed directions
  have valid := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) hadd hpair
  have hr : rateAllowed (L:=L) (revisedRate L rx) := fun i {U} _ => revised_range L rx i U
  have eq := Initial.Access.joint_narrow_eq hc hx C ht (extraEnabled L (B.en rx))
    (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx)) valid (rate_allowed _ hr)
  refine ⟨0,?_,?_⟩
  · intro panel mixed
    simpa only [zero_div,add_zero] using Initial.mixed_exterior_exact L hn hc unit panel mixed
  rw [add_zero]
  have bound := Initial.Access.gross_final_revised_bound rx hc hx C ht H E W hT hfar full
    hp hq hdir hl hw ws hpos valid
  exact Or.inl (smaller_ledger W bound (remaining_ledger W rx H far full hc hT eq hP))

theorem narrow_integrality_ratio (law : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (path : PathEstimates) (projection : SignedConstruction)
    (contacts : NarrowConstruction) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 :=
  joint_heads_integrality_ratio law mixed ⟨path,projection,joint_of_narrow contacts⟩
end Reservations.Manuscript
#print axioms Reservations.Manuscript.joint_of_narrow
#print axioms Reservations.Manuscript.narrow_integrality_ratio
