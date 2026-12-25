import Reservations.PanelStatement
import Reservations.MixedHeadExact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false



/-!
# Theorem 1.1 with mixed candidate credit
The original theorem in Reservations.Manuscript needs only nonmixed
endpoints. This separate route uses the same tours, schedule and
child trees but a weaker price requirement. A successful proof by
this route also requires the 22 positive mixed endpoint inequalities.

The existing name RemainingMixed denotes the remaining calculations
for the nonmixed chart. The new mixed tariff hypothesis is explicitly
called Exterior.MixedChart.Endpoints.
-/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
section GeneralProvider
variable [scheduleSource : Reservations.Bands.Schedules.Provider]
set_option maxHeartbeats 5500000

private theorem combine_mixed_ledger {lhs a p h r b t rhs : ℝ} (total : lhs ≤ a+p+h)
    (path : p ≤ -r-b) (head : h ≤ t+r) (bill : a+(t-b) ≤ rhs) : lhs ≤ rhs := by
  linarith only [total,path,head,bill]

/-- The site directions and their individual inequalities are supplied by
`lower_joint_price`. The remaining construction must respect this
same schedule when choosing the child trees and the path, split and later-contact witnesses. -/
def MixedPricing : Prop :=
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
          lowerNetSiteCost L rx p q t l i) → CoverReady L p q t l →
        ∃ chords : ∀ R, Labels (L.localPlan R).final.card,
          ∀ P : Grid.PriceFamily L (L.quoted chords), (∀ R, (P.search R).Bound) →
          ∃ (a : Grid.PriceFamily.Played P W)
          (C : ChildTrees D) (B : SpokeInputs W) (Bs Bl : ℝ)
          (mid : Finset (Fin (C.fullPrescription K₀).count))
          (g : Paths.Global.Ledger) (u : Paths.Global.TourTerms),
          (∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
            (paperDiagramAt hc C L ht (by omega) z).SelectiveAt c) ∧
          TourAt c Bs ∧ TourAt c Bl ∧
          a.Charges C hc ht mid (Fin.last n) g u ∧
          let β := a.price K₀ g u
          atSites L (lowerNetSiteCost L rx p q t l) - Reservations.Directed.childRoom hc L +
            Initial.mixedBalance hc hx C ht β ≤
              allowanceTotal W (guaranteed W hc) +
              13.51*tourGain hc W (m.H s) (m.D s) Bs +
              1.04*tourGain hc W (m.H s) (m.D s) Bl + 2.70*B.gain hc


/-- Every certificate for the ordinary price yields a certificate for
the mixed price with exactly the same witnesses. This comparison does
not require either family of numerical endpoint inequalities. -/
theorem mixed_of_pricing (account : Pricing) : MixedPricing := by
  intro n hn c x hc hx rc rx unit K₀ ht tight reg g s hs event good D L m
    full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
    l hl funded netpay ready
  obtain ⟨chords,quote⟩ :=
    account hn c x hc hx rc rx unit K₀ ht tight reg s hs event good
      full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
      l hl funded netpay ready
  refine ⟨chords,fun P hP => ?_⟩
  obtain ⟨a,C,B,Bs,Bl,mid,G,u,signed,ts,tl,ai,reduced⟩ := quote P hP
  refine ⟨a,C,B,Bs,Bl,mid,G,u,signed,ts,tl,ai,?_⟩
  let β := a.price K₀ G u
  exact (add_le_add le_rfl (Initial.mixed_le_second hc hx C ht β)).trans reduced

end GeneralProvider

-- The older existential corollaries use the canonical schedule fixed
-- in the original request. The pricing definitions above remain general.
local instance : Reservations.Bands.Schedules.Provider := Reservations.Bands.Schedules.fallback
set_option maxHeartbeats 6000000
variable {n : ℕ} {c x : Vec (n+1)}

/-- The tour comparison is independent of the scalar exterior score. -/
theorem mixed_head_bound {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table) {q β τ : ℝ}
    (w : TourAt c β) (bound : headAt hc L tab q β ≤ τ) :
    HeadRowOpen hc tab L q τ := by
  have nn := (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel : 0 ≤ poleCost)
  have low := mul_le_mul_of_nonneg_left (sub_le_sub_left (tourOpt_le hc w) (3/2)) nn
  unfold HeadRowOpen PricedHead.headBillAt
  unfold headAt at bound
  linarith only [low,bound]

/-- The retention table is constructed from the exact head liability.
The tested thresholds are those in the diagram of §8. -/
theorem mixed_priced (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : MixedPricing)
    (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (rc : RationalData c)
    (rx : RationalData x) (unit : lpCost c x = 1)
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e)
    (low : 3/2-tourOpt c < (Column.margin:ℝ))
    (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (event : (s:ℝ) ∉ (metricData (by omega) hc hx unit ht).shifts.events)
    (good : let g := (metricData (by omega) hc hx unit ht).shifts
            gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e)) :
    PricedHead.Request (by omega) hc hx unit ht s hs := by
  have ext := Regional.necessary (by omega) hc hx unit
  let D := ProjectionBound.band c x s hs
  let L := provided D hx
  let m := metricData (by omega) hc hx unit ht
  intro full test middle direct fee site T hT W score
  have reg : Regional.NoLargeFamily (n+1) c x (Column.margin:ℝ) := by
    change Regional.Necessary c x _ at ext ⊢
    exact ⟨fun I _ d sep => (ext.1 I d sep).trans low.le,
      fun I K _ d b => (ext.2 I K d b).trans low.le⟩
  have small : totalScore W hc (m.H s) < (Column.margin:ℝ) + m.D s :=
    score.trans_lt (add_lt_add_left low _)
  obtain ⟨p,hp,sitepay,q,hq,lowpay,t,hdir,highpay,l,hl,funded,netpay,transfer⟩ := lower_joint_price L rx full
  obtain ⟨chords,quote⟩ :=
    account hn c x hc hx rc rx unit K₀ ht tight reg s hs event good
      full test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay
      l hl funded netpay (cover_ready full hp hq hdir hl)
  obtain ⟨P,hP⟩ := Grid.PriceFamily.exists_bound (L.quoted chords) full
  obtain ⟨a,C,B,Bs,Bl,mid,g,u,signed,ts,tl,ai,reduced⟩ := quote P hP
  have pathcost := ai.comparisons (by omega) unit full
  let β := a.price K₀ g u
  have tβ : TourAt c β := pathcost.tour.tour
  have cancel := paper_path_transfer pathcost full (le_refl β)
  dsimp only at reduced
  let M := HeadT1.bestSplit L
  have balance := Initial.mixed_charge_bound hc hx C ht (by omega) β
  have raw := transfer hc (((C.fullPrescription K₀).withMid mid).links L hc ht) W β
    (Initial.mixedCharge hc hx C ht (by omega) M β)
  have price := combine_mixed_ledger raw cancel balance (lower_to_gross L rx p q t l reduced)
  obtain ⟨ε,he,hp⟩ := table_budget
  obtain ⟨tab,need,head,_⟩ := Initial.mixed_rows hc hx C ht (by omega) M he
  let links := ((C.fullPrescription K₀).withMid mid).links L hc ht
  let σ := links.path - pathAt hc links W (fun _ _ => 0) β
  have path : links.path ≤ pathAt hc links W (fun _ _ => 0) β + σ := by
    unfold σ
    exact le_of_eq (by ring)
  have signedAt : LocalSigned hc hx C ht (by omega) tab := by
    intro z hz _
    exact Purchase.Offer.Diagram.projAt_of_selective _
      (diagramWith_nested (Nat.succ_pos n) (Fin.last n) _ _ (by omega) ht hc) (signed z hz)
  have buy : BuyOpen hc L ht C tab := by
    intro z hz hcut
    exact paperFlows (Nat.succ_pos n) C L hc ht hz (by omega) ht (Fin.last n)
      (signedAt z hz hcut) (need z hz hcut)
  have head' : HeadRowOpen hc tab L (L.mixedScore M + (Column.precision:ℝ))
      (Initial.mixedCharge hc hx C ht (by omega) M β) := by
    have bound := mixed_head_bound hc L tab tβ (head β)
    unfold HeadRowOpen PricedHead.headBillAt at bound ⊢
    linarith only [bound,hp]
  refine assemble_withMid (by omega) hc unit ht W C tab mid
    (fun _ _ => 0) buy _ (Initial.mixed_exterior_exact L hn hc unit panels mixed) ?_
  exact pricedPaid_of_rows hc links W _ tab _ (path_bound hc _ _ _ tβ path) head'
    (B.pair_row (by omega) hc unit ht hT _ ts tl price)

/-- Sections 14 and 15, with the costs normalized to one. -/
theorem mixed_normalized (panels : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : MixedPricing)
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
  have p := mixed_priced panels mixed account (by omega) hc hx rc rx unit ht (lt_of_not_ge hm) low s hi he good
  have links := PricedHead.toLinks hn hc hx unit ht s hi low p
  have req : ProjectionBound.Request hn hc hx unit ht s hi := by
    intro full T' hT' W
    obtain ⟨a⟩ := links full T' hT' W (LinkReduction.score_bound hn hc unit ht W)
    exact ⟨a.project unit ht⟩
  obtain ⟨a,r,alloc⟩ := ProjectionBound.sweep hn hc hx unit ht s hi req
  obtain ⟨b⟩ := a.atShift hn hc hx unit ht.1 (alloc.budget hn hc hx unit ht)
  exact b.finish good

section General
variable {j : ℕ} {C X : Vec j}
theorem mixed_rational (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : MixedPricing) (hn : 3 ≤ j)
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
    obtain ⟨v,w,hw,ub⟩ := mixed_normalized law mixed account hn hd hx rd rx one
    have scale : tourCost d w = tourCost C w / lpCost C X := by
      unfold tourCost
      rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
        ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
    rw [scale] at ub
    exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩
  

/-- The arbitrary real subtour point in Theorem 1.1. -/
theorem mixed_unrounded (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : MixedPricing) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : TourAt C (uniform * lpCost C X) :=
  real_of_rational uniform (fun _ _ => mixed_rational law mixed account hn) hc hx

theorem mixed_tour (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : MixedPricing) (hn : 3 ≤ j)
    (hc : IsMetric C) (hx : X ∈ subtourLP j) : DraftTour C X :=
  strict_of_uniform hc hx (mixed_unrounded law mixed account hn hc hx)

theorem mixed_integrality_ratio (law : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) (account : MixedPricing) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 := by
  rw [Statement.ratio_eq]
  exact lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => mixed_unrounded law mixed account hn hc hx) hn hc uniform_pos)) uniform_lt


/-- A proof of ordinary Pricing keeps the original hypotheses.
Only the mixed route uses the extra table. -/
theorem integrality_ratio_of_either (law : Exterior.PanelChart.Endpoints)
    (certificate : Pricing ∨ (Exterior.MixedChart.Endpoints ∧ MixedPricing)) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 := by
  rcases certificate with ordinary|⟨mixed,account⟩
  · exact integrality_ratio law ordinary
  exact mixed_integrality_ratio law mixed account

end General
end Reservations.Manuscript
#print axioms Reservations.Manuscript.mixed_of_pricing
#print axioms Reservations.Manuscript.mixed_priced
#print axioms Reservations.Manuscript.mixed_integrality_ratio
#print axioms Reservations.Manuscript.integrality_ratio_of_either
