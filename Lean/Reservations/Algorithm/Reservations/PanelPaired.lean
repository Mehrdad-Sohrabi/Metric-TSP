import Reservations.SiteReversePrimary
import Reservations.SiteCaseRequired
import Reservations.SiteSoleRequired
import Reservations.SiteClassRequired
import Reservations.ProposalRequired
import Reservations.SiteNeedyValid
import Reservations.SiteExtraPrice
import Reservations.SiteExtraCover
import Reservations.SiteFixedPair
import Reservations.JointStopped
import Reservations.SiteDensePrice
import Reservations.InteriorReduction
import Reservations.SiteLowBonus
import Reservations.JointCounted
import Reservations.PathEstimates
import Reservations.SiteAccessMute
import Reservations.SiteAccessValue
import Reservations.SitePairedPrice
import Reservations.SitePairPlan
import Reservations.PanelPhysical
import Reservations.SiteSuppressedPrice
import Reservations.SiteFarCover
import Reservations.SiteMaskedPrice
import Reservations.SiteMuteRecover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Ratio reduction after activating the pair and suppressing unused directions (§§8–12)

The two incoming directions can use the same physical attachment.
Only the retained directions are charged to the laminar transfer.
The activated pair, additional far contact and path bases coexist in a single tree.
The account is charged the balance after activation once, with all other
site costs evaluated after subtracting their actual credits.
-/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 5500000

private theorem combine_pair_rows {lhs a p h r b t rhs : ℝ} (total : lhs ≤ a+p+h)
    (path : p ≤ -r-b) (head : h ≤ t+r) (bill : a+(t-b) ≤ rhs) : lhs ≤ rhs := by
  linarith only [total,path,head,bill]


private theorem price_activated_sites {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T : Finset (Label (n+1))} (W : Realized L T) (A : Additional) {Z : SiteRequests L}
    (H : Z.Selection) {C : ChildTrees D} (E : H.plan.Placed C)
    {net price other : Fin L.m → ℝ} {head surviving child : ℝ}
    (point : ∀ i, L.price i * (price i + net i - H.fixed E i) ≤ spendable W i + other i)
    (balance : head ≤ surviving + atSites L net)
    (paid : (∑ i, other i) + surviving - child ≤
      13.51*A.split + 1.04*A.later + 2.70*A.spokes) :
    atSites L price - child + head ≤ wholeFunds W A + chargedAmount C L E.credited := by
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at h
  rw [wholeFunds_eq,H.fixed_eq E]
  unfold atSites at balance ⊢
  linarith only [h,balance,paid]

def PairedConstruction : Prop :=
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
          ∃ (F : Discount.ForestPlan rx W) (S R : ConnectorQuote c x),
          F.CaseRequired hc (m.H s) (m.D s) S R H far
            (Initial.Access.extraRemainder hc hx C ht Z B.inc (B.en rx) (B.pair rx) rx) (Reservations.Directed.childRoom hc L)

structure PairedSettlement : Prop where
  path : PathEstimates
  projection : SignedConstruction
  contacts : PairedConstruction

variable {n : ℕ} {c x : Vec (n+1)}

theorem paired_priced (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : PairedSettlement)
    (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (rc : RationalData c)
    (rx : RationalData x) (pos : ∀ e, 0 < x e) (unit : lpCost c x = 1)
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e)
    (low : 3/2-tourOpt c < (Column.margin:ℝ))
    (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (event : (s:ℝ) ∉ (metricData (by omega) hc hx unit ht).shifts.events)
    (good : let g := (metricData (by omega) hc hx unit ht).shifts
            gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e)) :
    FundedSweep.Request (by omega) hc hx unit ht s hs := by
  have ext := Regional.necessary (by omega) hc hx unit
  let D := ProjectionBound.band c x s hs
  let L := provided D hx
  let m := metricData (by omega) hc hx unit ht
  intro full T hT W
  obtain ⟨test,middle⟩ := L.hard_case (by omega) hc unit low
  have site := (SiteTest.floor_bound (by omega) hc unit ht L).trans_lt (add_lt_add_left low _)
  have direct := (L.score_bound (by omega) hc unit).trans_lt low
  have fee := L.hard_budget (by omega) hc unit low
  have score := total_score_le W (by omega) hc unit ht
  have reg : Regional.NoLargeFamily (n+1) c x (Column.margin:ℝ) := by
    change Regional.Necessary c x _ at ext ⊢
    exact ⟨fun I _ d sep => (ext.1 I d sep).trans low.le,
      fun I K _ d b => (ext.2 I K d b).trans low.le⟩
  have small : totalScore W hc (m.H s) < (Column.margin:ℝ) + m.D s :=
    score.trans_lt (add_lt_add_left low _)
  obtain ⟨p,hp,sitepay,q,hq,lowpay,t,hdir,highpay,l,hl,netpay,transfer⟩ := counted_joint_price L rx full

  obtain ⟨w,hw,ws⟩ := secondary_ready L rx

  obtain ⟨P,quote⟩ := account.path L (by omega) hc unit K₀ ht full T hT W
  obtain ⟨H⟩ := counted_selection full hp hq hdir hl hw
  obtain ⟨far,hfar⟩ := far_directions L full
  let B := supplement L rx
  have hB : B.Valid H := supplement_valid H hq hw
  have fund :=
    account.contacts hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good
      (positive_trials L pos)
      full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
      l hl netpay w hw ws far H hfar
  obtain ⟨C,hadd,hpair,reversed,sub,E,edges,_,directions⟩ :=
    reverse_extra_cover H hfar hdir hl hw B hB P
  obtain ⟨g,u,pathcost⟩ := quote C sub
  obtain ⟨F,S,R',classDue⟩ := fund C E hadd hpair reversed directions
  have due := F.case_required H E hT hfar full hp hq hdir hl hw ws (positive_trials L pos) classDue
  have settled := Initial.Access.reduce_required hc hx C ht (fundedRequests L p q t l w)
    B.inc (B.en rx) (B.pair rx) rx (by omega : 2 ≤ n) unit F due
  obtain ⟨A,other,modify,point,billed⟩ := F.deliver (by omega) hc unit ht hT full S R' settled

  let mid := P.middleSet K₀ sub
  have sep : MiddleSeparates C L (K:=K₀) mid := P.middle_not_attach K₀ sub
  let β := tourOpt c
  have tβ : TourAt c β := optimal_tour (by omega)
  have cancel := paper_path_transfer pathcost full (tourOpt_le hc pathcost.tour.tour)
  let Z := fundedRequests L p q t l w
  let bonus := fun i => lowBonus (bonusRate L rx) Z B.inc (B.pair rx) i (L.U i) +
      lowBonus (bonusRate L rx) Z B.inc (B.pair rx) i (L.V i)
  let net := fun i => H.enabledNet (B.far far) (B.en rx) (fun j U => B.inc j U + B.pair rx j U) i -
      bonus i - H.lowRefund (B.far far) (B.en rx) i
  have reduced := price_activated_sites W A H E (price:=countedSiteCost L rx p q t l)
    (net:=net) point
    (le_refl (Initial.Access.extraBalance hc hx C ht Z B.inc (B.en rx) (B.pair rx) (bonusRate L rx) β +
      atSites L net)) billed
  let M := HeadT1.bestSplit L
  have balance := Initial.Access.extra_pair hc hx C ht H (B.far far) B.inc (B.en rx)
    (B.pair rx) (bonusRate L rx) hadd hpair (fun i {U} _ => bonusRate_range L rx i U)
    bonus (fun _ => le_refl _) β
  have raw := transfer hc (((C.fullPrescription K₀).withMid mid).links L hc ht) W β
    (Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) β)
  have price := combine_pair_rows raw cancel balance (counted_to_gross L rx p q t l reduced)
  obtain ⟨ε,he,hp⟩ := table_budget
  obtain ⟨tab,need,head⟩ := Initial.Access.extra_rows hc hx C ht (by omega) H (B.far far) (B.en rx) reversed he
  let links := ((C.fullPrescription K₀).withMid mid).links L hc ht
  let σ := links.path - pathAt hc links W (fun _ _ => 0) β
  have path : links.path ≤ pathAt hc links W (fun _ _ => 0) β + σ := by
    unfold σ
    exact le_of_eq (by ring)


  have buy : BuyOpen hc L ht C tab := by
    intro z hz cut
    exact stoppedFlows hc hx C ht (by omega) need hz cut (account.projection hc C ht (by omega) z hz)
  have head' : HeadRowOpen hc tab L (L.mixedScore M + (Column.precision:ℝ))
      (Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) β) := by
    have bound := mixed_head_bound hc L tab tβ (head β)
    unfold HeadRowOpen PricedHead.headBillAt at bound ⊢
    linarith only [bound,hp]

  exact surplus_rows (by omega) hc unit ht hT W C tab (fun _ _ => 0) buy _
    (Initial.mixed_exterior_exact L hn hc unit panels mixed) A modify edges sep
    (path_bound hc _ _ _ tβ path) head' price

theorem paired_normalized (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : PairedSettlement)
    (hn : 3 ≤ n+1) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (rc : RationalData c)
    (rx : RationalData x) (pos : ∀ e, 0 < x e) (unit : lpCost c x = 1) : TourAt c uniform := by
  obtain ⟨T,ht⟩ := exists_isKruskal (by omega : 2 ≤ n+1) (-c)
  by_cases hm : (∑ e ∈ T, c e) ≤ 1-(Column.margin:ℝ)
  · have price := cheap hn hc hx ht.1 (by rw [unit]; linarith)
    rwa [unit,mul_one] at price
  by_cases low : 3/2-tourOpt c < (Column.margin:ℝ)
  swap
  · obtain ⟨v,w,hw,he⟩ := attained hn hc hx
    exact ⟨v,w,hw,by unfold uniform; linarith⟩
  let g := (metricData hn hc hx unit ht).shifts
  obtain ⟨s,hi,he,good⟩ := g.choose
  have p := paired_priced panels mixed account (by omega) hc hx rc rx pos unit ht (lt_of_not_ge hm) low s hi he good
  obtain ⟨a,r,alloc⟩ := FundedSweep.sweep hn hc hx unit ht s hi p
  obtain ⟨b⟩ := a.atShift hn hc hx unit ht.1 (alloc.budget hn hc hx unit ht)
  exact b.finish good

section General
variable {j : ℕ} {C X : Vec j}
theorem paired_positive (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : PairedSettlement) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) (rc : RationalData C) (rx : RationalData X) (pos : ∀ e, 0 < X e) :
    TourAt C (uniform * lpCost C X) := by
  cases j with
  | zero => omega
  | succ k =>
    rcases (lp_nn hc hx).eq_or_lt with hz|hp
    · exact zero_cost hn hc hx hz.symm
    let d : Vec (k+1) := fun e => C e / lpCost C X
    have hd : IsMetric d := by
      refine ⟨fun e => div_nonneg (hc.nonneg e) hp.le, fun i j k => ?_⟩
      unfold d
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hc.triangle i j k) hp.le
    have one : lpCost d X = 1 := by
      change (∑ e ∈ edgeFinset (k+1), C e / lpCost C X * X e) = 1
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_self hp.ne'
    have rd : RationalData d := by
      choose a ha using rc
      choose b hb using rx
      refine fun e => ⟨a e / ∑ f ∈ edgeFinset (k+1), a f * b f, ?_⟩
      simp only [d, lpCost, ha, hb, Rat.cast_div, Rat.cast_sum, Rat.cast_mul]
    obtain ⟨v,w,hw,ub⟩ := paired_normalized law mixed account hn hd hx rd rx pos one
    have scale : tourCost d w = tourCost C w / lpCost C X := by
      unfold tourCost
      rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
        ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
    rw [scale] at ub
    exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩
  

/-- The arbitrary real subtour point in Theorem 1.1. -/
theorem paired_unrounded (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : PairedSettlement) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : TourAt C (uniform * lpCost C X) :=
  real_of_rational uniform (fun _ _ hd hy rd ry =>
    dense_tour hn uniform hd hy ry (fun _ hx rx pos => paired_positive law mixed account hn hd hx rd rx pos)) hc hx

theorem paired_tour (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : PairedSettlement) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : DraftTour C X :=
  strict_of_uniform hc hx (paired_unrounded law mixed account hn hc hx)

theorem paired_integrality_ratio (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : PairedSettlement) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 := by
  rw [Statement.ratio_eq]
  exact lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => paired_unrounded law mixed account hn hc hx) hn hc uniform_pos)) uniform_lt


#print axioms paired_integrality_ratio
end General
end Reservations.Manuscript
