import Reservations.PanelMixed
import Reservations.JointBudget
import Reservations.SiteChronologicalCover
import Reservations.PathGainAssembly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false



/-!
# Joint reduction for Theorem 1.1

The hypotheses below keep the path, signed and modification problems
separate. For each realized schedule, the path estimate picks the
blocks. Constructing the common tree in reverse order preserves
connectivity after each removal. On that same tree we price (S7)
only for selected sites, with the remaining sites paid directly.
-/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
section GeneralProvider
variable [scheduleSource : Reservations.Bands.Schedules.Provider]
set_option maxHeartbeats 5500000

private theorem combine_all_rows {lhs a p h r b t rhs : ℝ} (total : lhs ≤ a+p+h)
    (path : p ≤ -r-b) (head : h ≤ t+r) (bill : a+(t-b) ≤ rhs) : lhs ≤ rhs := by
  linarith only [total,path,head,bill]


def PathConstruction : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    ∀ K : Finset (Label (n+1)), ∀ ht : IsKruskal (-c) K,
      (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
      ∀ W : Realized L T, ∃ (chords : ∀ R, Labels (L.localPlan R).final.card)
        (P : Grid.PriceFamily L (L.quoted chords)), (∀ R, (P.search R).Bound) ∧
        ∀ (C : ChildTrees D) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R),
        ∃ (a : Grid.PriceFamily.Played P W) (g : Paths.Global.Ledger) (u : Paths.Global.TourTerms),
        a.Charges C hc ht (P.bases.middleSet K sub) (Fin.last n) g u

def SignedConstruction : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (hc : IsMetric c) (C : ChildTrees (ProjectionBound.band c x s hs))
    {K : Finset (Label (n+1))} (ht : IsKruskal (-c) K) (hn : 2 ≤ n+1)
    (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (assignedDiagram hc C ht hn z).ProjAt c

def ContactConstruction : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → ∀ rx : RationalData x,
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    Regional.NoLargeFamily (n+1) c x (Column.margin:ℝ) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := provided D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ R, (L.localPlan R).Full) →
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
        ∀ l : Fin L.m → ℝ, LargeDirections L rx l → HighFunding L rx l →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
          discountedSiteCost L rx p q t l i) → CoverReady L p q t l →

        ∀ w, WitnessDirections L w → SecondaryPaid L rx w →
        let Z := fundedRequests L p q t l w

        ∀ (H : Z.Selection) (C : ChildTrees D) (E : H.plan.Placed C),
          ReverseCover L C → (∀ j, ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j)) →
          ∃ (F : Discount.ForestPlan rx W) (S R : ConnectorQuote c x),
          F.Required hc (m.H s) (m.D s) S R (rootNetRemainder L rx p q t l w)
            (Initial.survivingBalance hc hx C ht (tourOpt c)) (Reservations.Directed.childRoom hc L)

structure Construction : Prop where
  path : PathConstruction
  projection : SignedConstruction
  contacts : ContactConstruction

end GeneralProvider

-- The older existential corollaries use the canonical schedule fixed
-- in the original request. The pricing definitions above remain general.
local instance : Reservations.Bands.Schedules.Provider := Reservations.Bands.Schedules.fallback
set_option maxHeartbeats 6000000
variable {n : ℕ} {c x : Vec (n+1)}

theorem physical_priced (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : Construction)
    (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (rc : RationalData c)
    (rx : RationalData x) (unit : lpCost c x = 1)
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
  obtain ⟨p,hp,sitepay,q,hq,lowpay,t,hdir,highpay,l,hl,funded,netpay,transfer⟩ := discounted_joint_price L rx full

  obtain ⟨w,hw,ws⟩ := secondary_ready L rx

  obtain ⟨chords,P,_,quote⟩ := account.path L (by omega) hc unit K₀ ht full T hT W
  obtain ⟨H,C,reversed,sub,E,edges,_,directions⟩ :=
    reverse_witness_cover full hp hq hdir hl hw P.bases
  obtain ⟨a,g,u,ai⟩ := quote C sub
  obtain ⟨F,S,R',due⟩ :=
    account.contacts hn c x hc hx rc rx unit K₀ ht tight reg s hs event good
      full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
      l hl funded netpay (cover_ready full hp hq hdir hl) w hw ws H C E reversed directions
  obtain ⟨A,other,modify,point,billed⟩ := F.deliver (by omega) hc unit ht hT full S R' due

  let mid := P.bases.middleSet K₀ sub
  have sep : MiddleSeparates C L (K:=K₀) mid := P.bases.middle_not_attach K₀ sub
  have pathcost := ai.comparisons (by omega) unit full
  let β := tourOpt c
  have tβ : TourAt c β := optimal_tour (by omega)
  have cancel := paper_path_transfer pathcost full (tourOpt_le hc pathcost.tour.tour)
  have reduced := price_root_sites W A H E (root_site_price H E full hq hdir W point) (Initial.root_assigned hc hx C ht H E β) billed
  let M := HeadT1.bestSplit L
  have balance := Initial.root_charge_bound hc hx C ht β
  have raw := transfer hc (((C.fullPrescription K₀).withMid mid).links L hc ht) W β
    (Initial.rootChargeAt hc hx C ht β)
  have price := combine_all_rows raw cancel balance (discounted_to_gross L rx p q t l reduced)
  obtain ⟨ε,he,hp⟩ := table_budget
  obtain ⟨tab,need,head⟩ := Initial.root_rows hc hx C ht (by omega) he
  let links := ((C.fullPrescription K₀).withMid mid).links L hc ht
  let σ := links.path - pathAt hc links W (fun _ _ => 0) β
  have path : links.path ≤ pathAt hc links W (fun _ _ => 0) β + σ := by
    unfold σ
    exact le_of_eq (by ring)


  have buy : BuyOpen hc L ht C tab := by
    intro z hz cut
    apply siteFlows (Nat.succ_pos n) C L hc ht hz (by omega) ht (Fin.last n)
    · exact account.projection hc C ht (by omega) z hz
    · have h := need z hz cut
      unfold siteNeedOf at h
      rw [div_le_iff₀ J_pos',mul_comm (tab.value _)] at h
      exact h
  have head' : HeadRowOpen hc tab L (L.mixedScore M + (Column.precision:ℝ))
      (Initial.rootChargeAt hc hx C ht β) := by
    have bound := mixed_head_bound hc L tab tβ (head β)
    unfold HeadRowOpen PricedHead.headBillAt at bound ⊢
    linarith only [bound,hp]

  exact surplus_rows (by omega) hc unit ht hT W C tab (fun _ _ => 0) buy _
    (Initial.mixed_exterior_exact L hn hc unit panels mixed) A modify edges sep
    (path_bound hc _ _ _ tβ path) head' price

theorem physical_normalized (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : Construction)
    (hn : 3 ≤ n+1) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (rc : RationalData c)
    (rx : RationalData x) (unit : lpCost c x = 1) : TourAt c uniform := by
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
  have p := physical_priced panels mixed account (by omega) hc hx rc rx unit ht (lt_of_not_ge hm) low s hi he good
  obtain ⟨a,r,alloc⟩ := FundedSweep.sweep hn hc hx unit ht s hi p
  obtain ⟨b⟩ := a.atShift hn hc hx unit ht.1 (alloc.budget hn hc hx unit ht)
  exact b.finish good

section General
variable {j : ℕ} {C X : Vec j}
theorem physical_rational (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : Construction) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) (rc : RationalData C) (rx : RationalData X) :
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
    obtain ⟨v,w,hw,ub⟩ := physical_normalized law mixed account hn hd hx rd rx one
    have scale : tourCost d w = tourCost C w / lpCost C X := by
      unfold tourCost
      rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
        ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
    rw [scale] at ub
    exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩
  

/-- The arbitrary real subtour point in Theorem 1.1. -/
theorem physical_unrounded (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : Construction) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : TourAt C (uniform * lpCost C X) :=
  real_of_rational uniform (fun _ _ => physical_rational law mixed account hn) hc hx

theorem physical_tour (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : Construction) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : DraftTour C X :=
  strict_of_uniform hc hx (physical_unrounded law mixed account hn hc hx)

theorem physical_integrality_ratio (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : Construction) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 := by
  rw [Statement.ratio_eq]
  exact lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => physical_unrounded law mixed account hn hc hx) hn hc uniform_pos)) uniform_lt


#print axioms physical_integrality_ratio
end General
end Reservations.Manuscript
