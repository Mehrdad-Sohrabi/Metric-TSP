import Reservations.CloudJointReclaimed
import Reservations.CloudJointSettlement
import Reservations.CloudKruskalFeeMate
import Reservations.CloudAcyclicMate

/-! Terminal rebates with the unused signed secondary and mate fees.
Each of the three shortages uses the same regional estimate. -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 3500000
set_option maxRecDepth 11500

def TerminalConstruction : Prop :=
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
          ∃ (far' : Fin L.m → Piece (n+1) → ℝ) (cost : ℝ),
            HeadRebate hc L ht C (Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) (tourOpt c))
              ((gamma:ℝ) * gatedGain hc hx C ht H far' (B.en rx) mass rates - cost) ∧
            let rest := lowerRemainder hc hx C ht (B.en rx) mass rates +
              (gamma:ℝ) * ChainWalls.switchMean (Nat.succ_pos n) C L hc ht (T:=K₀) (Fin.last n) + cost -
              atSites L (H.mateFee C (B.far far) (B.en rx)) -
              returnedSurplus hc hx C ht (B.en rx) mass rates - ∑ i, secondaryCredit W i
            Sparse.Shore.NetShortage W hc due pole rest → False

set_option maxHeartbeats 14000000 in
theorem joint_of_terminal (pay : TerminalConstruction) : JointConstructionPool := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m hpos full
    test middle direct fee site T hT W small p hp hpool sitepay q hq lowpay t hdir highpay l hl netpay
    w hw ws Z far H hfar
  let B := Cheap.plan L rx
  refine ⟨B,Cheap.valid H hq hw,∑ i, Cheap.take L i,
    sum_nonneg (fun i _ => Cheap.take_nonneg L i),Cheap.cover H hfar hdir hl hw hq,?_⟩
  intro C E hadd hpair reversed directions narrow
  have low : uniform < tourOpt c := by unfold uniform; linarith only [narrow]
  have hP :=
    pay hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good hpos full test middle direct
      fee site T hT W small p hp hpool sitepay q hq lowpay t hdir highpay l hl netpay w hw ws far H hfar
      C E hadd hpair reversed directions low
  have valid := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) hadd hpair
  have initial := Initial.Access.actualDue_le rx hx C H E W far full hq hdir valid netpay
  have actual (i : Fin L.m) :=
    (add_le_add (Initial.Access.adjustedDue_le rx hx C H E W far i) le_rfl).trans (initial i)
  have sites (i : Fin L.m) (positive : 0 < Initial.Access.adjustedDue rx hx C H E W far i) :
      pendingSite W i := by
    have h := (lt_add_of_pos_left _ positive).trans_le (actual i)
    have h₀ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 18.55) (Early.funds_nn L i)).trans_lt h
    have hz : (L.trial i).z < (k0:ℝ) := lt_of_not_ge fun hk =>
      h₀.not_ge (actual_upper_paid H E W hc hT hfar full hp hq hdir hl hw ws hpos hk)
    refine ⟨hz,Cheap.remaining_far H E W hc hT hfar full hp hq hdir hl hw ws hpos hz ?_⟩
    unfold Initial.Access.adjustedDue at positive
    linarith only [positive,initial i]
  refine ⟨exteriorCredit L (tourOpt c),fun _ _ => exteriorCredit_bound L le_rfl,Or.inr ?_⟩
  intro panel mixed
  have shift : 0 ≤ shiftRoom (m.H s) (m.D s) (m.residual s) :=
    shiftRoom_nonneg (Δ:=1-∑ e ∈ K₀, c e) (by linarith only [tight]) good.le
  have pr := Sparse.prices H E W hc hT hfar full hq hdir hw sites actual
  have cover := fun (i : Fin L.m) => (add_le_add (actual i) le_rfl).trans
    (Initial.Access.covered_sites rx hc hx C H E W hT hfar full hp hq hdir hl hw ws hpos i)
  obtain ⟨far',cost,allowed,deny⟩ := hP pr cover
  obtain ⟨b,_,ext,cap⟩ :=
    wall_reclaimed_gap hc hx C ht W rx H E far B hadd hpair hn unit (∑ i, Cheap.take L i) far' panel mixed
  have paid := Sparse.Shore.room_with_mate_fees W hc rx full hT hn unit ht pr hpos shift low ext
  have increase := Initial.Access.adjusted_with_mate rx hc hx C H E W hT hfar full
    hp hpool hq hdir hl hw ws valid hpos netpay
  exact contact_choice W hc rx (.inl rfl)
    (comparison_of_shortage W hc rx full hT hn unit ht H far
      (Initial.Access.adjusted_balance_exact rx hc hx C ht H E W far)
      cover
      (fun A => site_alternatives H E W hc hT hfar full hq hdir hw hn unit _ (A.filter (pendingSite W))
        (fun _ hi => (mem_filter.mp hi).2.2.2.2.2.1)
        (fun _ hi => (mem_filter.mp hi).2.2.2.2.2.2) actual)
      sites (fun no => by
        have bad := Sparse.reclaim (no _ allowed) cap
        have focused := Sparse.Shore.distant_shortage hc hT full hn unit pr bad
        rw [add_right_comm _ ((poleCost:ℝ)*(tourOpt c-uniform))] at focused
        exact False.elim (deny (Sparse.Shore.net_shortage hc paid increase focused))))

theorem terminal_integrality_ratio (law : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (path : PathEstimates) (projection : SignedConstruction)
    (contacts : TerminalConstruction) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 :=
  joint_heads_pool_integrality_ratio law mixed ⟨path,projection,joint_of_terminal contacts⟩
end Reservations.Manuscript
#print axioms Reservations.Manuscript.joint_of_terminal
#print axioms Reservations.Manuscript.terminal_integrality_ratio
