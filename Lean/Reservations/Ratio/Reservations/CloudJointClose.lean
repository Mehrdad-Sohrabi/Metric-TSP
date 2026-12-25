import Reservations.CloudJointTerminal
import Reservations.CloudRestoreRebate
import Reservations.CloudGuide
import Reservations.CloudRatioPath
import Reservations.DonorAdvanceSkyResult

/-! Assemble the common schedule, the actual head-table purchase and
the connector estimate for the same greedy realization. -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 3500000
set_option maxRecDepth 11500

open Sparse.Shore
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection

def ConnectorEstimate : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → ∀ rx : RationalData x, (∀ e, 0 < x e) →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    Regional.NoLargeFamily (n+1) c x (Column.margin:ℝ) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := make D hx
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
        (∀ i, isMedium L i → (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i)) →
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
          let B := Cheap.plan L rx
          ∀ (C : ChildTrees D) (E : H.plan.Placed C),
          H.LowAdditional C (B.far far) B.inc (B.en rx) (B.pair rx) →
          pairFound L C (B.en rx) (B.pair rx) →
          ReverseCover L C → (∀ j, ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j)) →

          let due := Initial.Access.adjustedDue rx hx C H E W far
          let mass := Z.extraAt (B.pair rx) B.inc
          let rates := rateMap (L:=L) (revisedRate L rx)
          let pole := (poleCost:ℝ)*(tourOpt c-uniform)
          uniform < tourOpt c →
          Sparse.Prices W due →
          (∀ i, due i + 18.55 * Early.funds L i + sideReceipt L i ≤ netBill rx H far W i) →
          (∑ i ∈ distant L due univ, due i) ≤ 16.15 * tourRoom W + (∑ i, secondaryCredit W i) +
            ∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ)

set_option maxHeartbeats 16500000 in
theorem terminal_of_connectors (physical : ConnectorEstimate) : TerminalConstruction := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m hpos full
    test middle direct fee site T hT W small p hp hpool sitepay q hq lowpay t hdir highpay l hl netpay
    w hw ws Z far H hfar B C E hadd hpair rev dirs due mass rates pole low pr net
  have phys := physical hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good hpos full
    test middle direct fee site T hT W small p hp hpool sitepay q hq lowpay t hdir highpay l hl netpay
    w hw ws far H hfar C E hadd hpair rev dirs low pr net
  let cost := atSites L (H.mateFee C (B.far far) (B.en rx))
  refine ⟨H.openDirection, cost, ?_, ?_⟩
  · unfold gatedGain
    refine discount_rebate hc hx C ht (by omega) _ _ H (B.far far) (B.en rx) rev ?_ ?_
    · rintro K P ⟨R,eq,allowed⟩
      rw [← eq]
      exact allowed.1
    · exact fun _ _ _ _ h => h.1.1
  intro rest directed
  have valid : rateAllowed (L:=L) (revisedRate L rx) :=
    fun i {U} _ => revised_range L rx i U
  have ok := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) hadd hpair
  have cash := returnedSurplus_nn hc hx C ht (B.en rx) mass rates ok (rate_allowed _ valid)
  have hsw := ChainWalls.switch_free (Nat.succ_pos n) C hc ht (T:=K₀) (Fin.last n) (hx:=hx)
  have rem : rest + (∑ i, secondaryCredit W i) ≤ 0 := by
    dsimp only [rest,cost]
    rw [sub_add_cancel,hsw,mul_zero,add_zero,add_sub_cancel_right]
    exact sub_nonpos.mpr ((lower_nonpos hc hx C ht (B.en rx) mass rates).trans cash)
  have pp : 0 ≤ (poleCost:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ poleCost)
  have ep : 0 ≤ (Column.precision:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.precision)
  have room : rest + (∑ i, secondaryCredit W i) ≤ pole + postSpokeRoom W hc +
      firstReturns hc D (HeadSite.childReturn L) + (poleCost:ℝ)*Column.precision :=
    rem.trans (add_nonneg (add_nonneg (add_nonneg (mul_nonneg pp (sub_nonneg.mpr low.le))
      (postSpokeRoom_nonneg W hc hT)) (firstReturns_nonneg hc D (HeadSite.childReturn_nn L)))
      (mul_nonneg pp ep))
  exact distant_payment hc room phys directed

theorem ratio_of_connectors (plain : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (physical : ConnectorEstimate) :
    Statement.Ratio Set.univ < 1499899562692 / 1000000000000 :=
  terminal_integrality_ratio plain mixed section_six signed (terminal_of_connectors physical)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.ratio_of_connectors
