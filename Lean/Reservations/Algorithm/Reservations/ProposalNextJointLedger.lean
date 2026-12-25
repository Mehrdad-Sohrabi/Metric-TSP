import Reservations.RegionalCreditPlacement
import Reservations.ProposalNextJoint
import Reservations.SpokeAdvanceMeanLedger
import Reservations.RegionalCreditTransfer
import Reservations.RegionalCreditSweep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Joint pricing after transferring incoming child savings -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 7200000
set_option maxRecDepth 12500

section Physical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T : Finset (Label (n+1))} (W : Realized L T) {Z : SiteRequests L}
    (H : Z.Selection) {C : ChildTrees D} (E : H.plan.Placed C)

theorem smaller_ledger {rx : RationalData x} {hc : IsMetric c}
    {full : ∀ R, (L.localPlan R).Full} {hT : Bands.Greedy L.priorityKey T} {a b d : ℝ}
    (bound : a ≤ b) (paid : Discount.Cutoff.Ledger W hc rx full hT (b - d)) :
    Discount.Cutoff.Ledger W hc rx full hT (a - d) := by
  obtain ⟨ev,P,pay⟩ := paid
  exact ⟨ev,P,fun z hz Y v => (add_le_add (sub_le_sub bound le_rfl) le_rfl).trans (pay z hz Y v)⟩

end Physical

/-- Price the prescribed edges before rounding the individual site charges. -/
def physicalTotal {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K) {T : Finset (Label (n+1))}
    (W : Realized (provided (ProjectionBound.band c x s hs) hx) T) (rx : RationalData x)
    {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
    (H : Z.Selection) (E : H.plan.Placed C)
    (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
    (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop) (β : ℝ) : ℝ :=
  (∑ i, Discount.rest rx W (physicalPrice H E) i) +
    (Initial.Access.extraCharge hc hx C ht H far en β + pathDebit hc ht W C β)

/-- A change of retention must purchase the full diagram at the new
price. The zero alternative keeps the initial stopped-flow construction. -/
def HeadRebate {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (hc : IsMetric c) (L : D.Schedules hx) {K : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K) (C : ChildTrees D) (reference rebate : ℝ) : Prop :=
  rebate = 0 ∨ ∃ tab, BuyOpen hc L ht C tab ∧
    headAt hc L tab (L.mixedScore (HeadT1.bestSplit L)) (tourOpt c) ≤
      reference - rebate + (extCost:ℝ)*precision

def JointConstruction : Prop :=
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

structure JointSettlement : Prop where
  path : PathEstimates
  projection : SignedConstruction
  contacts : JointConstruction

variable {n : ℕ} {c x : Vec (n+1)}

theorem joint_heads_priced (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlement)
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
  obtain ⟨p,hp,sitepay,q,hq,lowpay,t,hdir,highpay,l,hl,netpay,_⟩ := counted_joint_price L rx full

  obtain ⟨w,hw,ws⟩ := secondary_ready L rx

  obtain ⟨P,quote⟩ := account.path L (by omega) hc unit K₀ ht full T hT W
  obtain ⟨H⟩ := counted_selection full hp hq hdir hl hw
  obtain ⟨far,hfar⟩ := far_directions L full
  obtain ⟨B,_,surplus,hsurplus,place,fund⟩ :=
    account.contacts hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good
      (positive_trials L pos)
      full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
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

theorem joint_heads_normalized (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlement)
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
  exact (joint_heads_priced panels mixed account (by omega) hc hx rc rx pos unit ht
    (lt_of_not_ge hm) low s hi he good).elim

section General
variable {j : ℕ} {C X : Vec j}
theorem joint_heads_positive (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlement) (hn : 3 ≤ j)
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
    obtain ⟨v,w,hw,ub⟩ := joint_heads_normalized law mixed account hn hd hx rd rx pos one
    have scale : tourCost d w = tourCost C w / lpCost C X := by
      unfold tourCost
      rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
        ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
    rw [scale] at ub
    exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩
  

/-- The arbitrary real subtour point in Theorem 1.1. -/
theorem joint_heads_unrounded (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlement) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : TourAt C (uniform * lpCost C X) :=
  real_of_rational uniform (fun _ _ hd hy rd ry =>
    dense_tour hn uniform hd hy ry (fun _ hx rx pos => joint_heads_positive law mixed account hn hd hx rd rx pos)) hc hx

theorem joint_heads_tour (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlement) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : DraftTour C X :=
  strict_of_uniform hc hx (joint_heads_unrounded law mixed account hn hc hx)

theorem joint_heads_integrality_ratio (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : JointSettlement) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 := by
  rw [Statement.ratio_eq]
  exact lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => joint_heads_unrounded law mixed account hn hc hx) hn hc uniform_pos)) uniform_lt


#print axioms joint_heads_integrality_ratio
end General
end Reservations.Manuscript
