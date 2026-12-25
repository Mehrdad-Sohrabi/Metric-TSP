import Reservations.CloudCyclePool
import Reservations.CloudCycleConstruction
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Integrality ratio with the actual choice of medium directions -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 7200000
set_option maxRecDepth 12500

variable {n : ℕ} {c x : Vec (n+1)}

theorem joint_heads_pool_priced (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlementPool)
    (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (rc : RationalData c)
    (rx : RationalData x) (pos : ∀ e, 0 < x e) (unit : lpCost c x = 1)
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e)
    (low : 3/2-tourOpt c < (Column.margin:ℝ))
    (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (event : (s:ℝ) ∉ (metricData (by omega) hc hx unit ht).shifts.events)
    (good : let g := (metricData (by omega) hc hx unit ht).shifts
            gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e)) :
    False := by
  have ext := Regional.necessary (by omega) hc hx unit
  let D := ProjectionBound.band c x s hs
  let L := provided D hx
  let m := metricData (by omega) hc hx unit ht
  have full := provided_full D hx
  obtain ⟨T,hT⟩ := Bands.exists_greedy (by omega : 1 ≤ n+1) L.priorityKey
  obtain ⟨W⟩ := L.construct hT
  have hfull := W.comparison (by omega) hc unit ht hT
  have hskip := W.positive_part (by omega) hc unit ht
  have narrow : uniform ≤ tourOpt c := by unfold uniform; linarith only [low]
  have reserve : 0 ≤ finalRoom (m.H s) (m.D s) (m.residual s) (tourOpt c) := by
    refine finalRoom_nonneg ?_ narrow
    exact shiftRoom_nonneg (Δ:=1-∑ e ∈ K₀, c e) (by linarith only [tight]) good.le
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
  obtain ⟨p,hp,hpool,sitepay,q,hq,lowpay,t,hdir,highpay,l,hl,netpay⟩ := counted_joint_price_pool L rx full

  obtain ⟨w,hw,ws⟩ := secondary_ready L rx

  obtain ⟨P,quote⟩ := account.path L (by omega) hc unit K₀ ht full T hT W
  obtain ⟨H⟩ := counted_selection full hp hq hdir hl hw
  obtain ⟨far,hfar⟩ := far_directions L full
  obtain ⟨B,_,surplus,hsurplus,place,fund⟩ :=
    account.contacts hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good
      (positive_trials L pos)
      full test middle direct fee site T hT W small p hp hpool sitepay q hq lowpay t hdir highpay
      l hl netpay w hw ws far H hfar
  obtain ⟨C,hadd,hpair,reversed,sub,E,edges,directions,X,disjoint,validX,creditX⟩ := place P
  obtain ⟨g,u,pathcost⟩ := quote C sub
  obtain ⟨saving,external,classDue⟩ := fund C E hadd hpair reversed directions low
  let mid := P.middleSet K₀ sub
  have sep : MiddleSeparates C L (K:=K₀) mid := P.middle_not_attach K₀ sub
  let β := tourOpt c
  have tβ : TourAt c β := optimal_tour (by omega)
  have cancel := paper_path_transfer pathcost full (tourOpt_le hc pathcost.tour.tour)
  let Z := fundedRequests L p q t l w
  let bonus := fun i => lowBonus (revisedRate L rx) Z B.inc (B.pair rx) i (L.U i) +
      lowBonus (revisedRate L rx) Z B.inc (B.pair rx) i (L.V i)
  let net := fun i => H.enabledNet (B.far far) (B.en rx) (fun j U => B.inc j U + B.pair rx j U) i -
      bonus i - H.lowRefund (B.far far) (B.en rx) i
  let M := HeadT1.bestSplit L
  have balance := Initial.Access.gross_revised_pair hc hx C ht H (B.far far) B.inc (B.en rx)
    (B.pair rx) rx hadd hpair bonus (fun _ => le_refl _) hn unit
  let links := ((C.fullPrescription K₀).withMid mid).links L hc ht
  let debit := links.path - pathAt hc links W L.sideCredit β + atSites L (Paths.Global.improvement L)
  have limit : debit ≤ -((R:ℝ)*L.art) := le_sub_iff_add_le.mp cancel
  have measured := physical_le_gross W H E rx (net:=net)
    (price:=countedSiteCost L rx p q t l) limit balance
  let reference := Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) β
  have paidRows : ∃ rebate, HeadRebate hc L ht C reference rebate ∧
      (∑ i, Discount.rest rx W (physicalPrice H E) i) +
        (Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) β + debit) -
        (Reservations.Directed.childRoom hc L + saving + rebate + surplus) + Discount.Cutoff.earnings rx W ≤
        sharedAllowance W hc (m.H s) (m.D s) β + finalRoom (m.H s) (m.D s) (m.residual s) β := by
    rcases classDue with paid | paid
    · refine ⟨0,.inl rfl,?_⟩
      have margin₀ : 0 ≤ atSites L (siteMargin L (countedSiteCost L rx p q t l)) :=
        sum_nonneg fun i _ => mul_nonneg (sitePrice_nonneg L i) (sub_nonneg.mpr (netpay i))
      obtain ⟨A,other,modify,point,total⟩ :=
        Discount.Cutoff.ledger_deliver W hc rx full hT (by omega) unit ht
          (child := Reservations.Directed.childRoom hc L + saving) (sub_le_sub (measured.trans (sub_le_self _ margin₀)) le_rfl) paid
      have rows := sum_le_sum (s:=univ) fun i _ => sub_le_iff_le_add'.mpr (point i)
      rw [Discount.rest_sum rx W (physicalPrice H E)] at rows
      have fits := total.trans (optimal_shared_allowance W hc (by omega) unit ht hT modify)
      unfold Discount.Cutoff.earnings
      refine le_trans ?_ (le_add_of_nonneg_right reserve)
      refine le_trans ?_ fits
      unfold β
      linarith only [rows,hsurplus]
    have physical :
        (∑ i, Discount.rest rx W (physicalPrice H E) i) +
          (Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) (tourOpt c) + debit) ≤
          physicalTotal hc hx C ht W rx H E (B.far far) (B.en rx) uniform +
            ((Collection.invV:ℝ) + (poleCost:ℝ))*(tourOpt c-uniform) := by
      have hd : debit ≤ pathDebit hc ht W C (tourOpt c) :=
        pathDebit_bound hc ht W C mid le_rfl cancel
      have path := hd.trans (pathDebit_growth W hc ht C narrow)
      unfold physicalTotal Initial.Access.extraCharge Initial.Access.retainedCharge siteHeadCharge
      linear_combination path
    obtain ⟨rebate,available,claim⟩ := paid panels mixed
    exact ⟨rebate,available,transfer_at_target W hc narrow measured physical claim⟩
  obtain ⟨rebate,available,billed⟩ := paidRows
  have table : ∃ tab, BuyOpen hc L ht C tab ∧
      headAt hc L tab (L.mixedScore M) β ≤ reference - rebate + (extCost:ℝ)*precision := by
    rcases available with zero|h
    · obtain ⟨ε,he,hp⟩ := table_budget
      obtain ⟨tab,need,head⟩ := Initial.Access.extra_rows hc hx C ht (by omega) H
        (B.far far) (B.en rx) reversed he
      refine ⟨tab,?_,?_⟩
      · intro z hz cut
        exact stoppedFlows hc hx C ht (by omega) need hz cut (account.projection hc C ht (by omega) z hz)
      rw [zero,sub_zero]
      exact (head β).trans (add_le_add le_rfl hp)
    exact h
  obtain ⟨tab,buy,head⟩ := table
  let σ := links.path - pathAt hc links W (fun _ _ => 0) β
  have path : links.path ≤ pathAt hc links W (fun _ _ => 0) β + σ := by
    unfold σ
    exact le_of_eq (by ring)

  have hext : 0 < (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
  have head' : HeadRowOpen hc tab L (L.mixedScore M + saving/(extCost:ℝ) + (Column.precision:ℝ))
      (reference - rebate - saving) := by
    have bound := mixed_head_bound hc L tab tβ head
    unfold HeadRowOpen PricedHead.headBillAt at bound ⊢
    rw [mul_add (extCost:ℝ),mul_add (extCost:ℝ),mul_div_cancel₀ _ hext.ne']
    linarith only [bound]

  let room := sharedAllowance W hc (m.H s) (m.D s) β + finalRoom (m.H s) (m.D s) (m.residual s) β
  have netPaid :
      (∑ i, Discount.rest rx W (physicalPrice H E) i) + (reference - rebate + debit) -
        (Reservations.Directed.childRoom hc L + saving) + Discount.Cutoff.earnings rx W ≤
        room + surplus := by
    unfold reference room
    linarith only [billed]
  have pair := price_joint_sites W H E rx hc links β (debit:=debit)
    (le_sub_iff_add_le.mpr le_rfl) netPaid
  rw [← add_assoc _ room surplus,add_right_comm _ surplus (chargedAmount C L E.credited)] at pair
  obtain ⟨allEdges,total⟩ := add_placement_credit disjoint edges validX creditX pair
  exact shared_rows (by omega) hc unit ht W narrow hfull hskip C tab (fun _ _ => 0) buy _
    (external panels mixed) allEdges sep
    (path_bound hc _ _ _ tβ path) head' total

theorem joint_heads_pool_normalized (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlementPool)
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
  exact (joint_heads_pool_priced panels mixed account (by omega) hc hx rc rx pos unit ht
    (lt_of_not_ge hm) low s hi he good).elim

section General
variable {j : ℕ} {C X : Vec j}
theorem joint_heads_pool_positive (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlementPool) (hn : 3 ≤ j)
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
    obtain ⟨v,w,hw,ub⟩ := joint_heads_pool_normalized law mixed account hn hd hx rd rx pos one
    have scale : tourCost d w = tourCost C w / lpCost C X := by
      unfold tourCost
      rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
        ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
    rw [scale] at ub
    exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩
  

/-- The arbitrary real subtour point in Theorem 1.1. -/
theorem joint_heads_pool_unrounded (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlementPool) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : TourAt C (uniform * lpCost C X) :=
  real_of_rational uniform (fun _ _ hd hy rd ry =>
    dense_tour hn uniform hd hy ry (fun _ hx rx pos => joint_heads_pool_positive law mixed account hn hd hx rd rx pos)) hc hx

theorem joint_heads_pool_tour (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlementPool) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : DraftTour C X :=
  strict_of_uniform hc hx (joint_heads_pool_unrounded law mixed account hn hc hx)

theorem joint_heads_pool_integrality_ratio (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlementPool) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 := by
  rw [Statement.ratio_eq]
  exact lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => joint_heads_pool_unrounded law mixed account hn hc hx) hn hc uniform_pos)) uniform_lt


#print axioms joint_heads_pool_integrality_ratio
end General
end Reservations.Manuscript
