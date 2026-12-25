import Reservations.MemberBills

/-!
# The fine-grained list with the members' bills

`MemberCharges.lean` moves the removed regions' prices `c_Q·∑ removedPhi` from the head row to the
sites as `memberCharge = c_Qχ(e + min(e,2))` per member. That charge is coarser than the draft's
member prices outside the one-small high case; at medium sites it makes the class comparison fail
(margin about `-1.15` at `z = κ₀`, `j = y`, `e = 1`). This file repeats the transfer with the
regional bill, `memberBill = c_Qχ(phiBill e_U + phiBill e_V)` (`MemberBills.lean`):

* `headRow_of_coreBill`: the core head row and the bills give the head row
  (`removedPhi_sites_bill`);
* `SiteBillOpen` and its three rate classes, with `bills_of_classes`, `sites_of_bills`,
  `gains_shiftBill` (the transfer `τ ↦ τ + ∑ s_i·memberBill_i`, `g ↦ g − memberBill` is exact);
* `BillFineOpen`: `MemberFineOpen` with the bill classes, and the chain `siteFine_of_billFine`,
  `draft_of_billFine`, `gap_of_billFine`;
* `billFine_of_memberFine`: the bill list is implied by the member list (`memberBill ≤
  memberCharge`), so the official reduction loses nothing by the change;
* `mediumBills_of_data`, `highBills_of_parts`: the medium class and the two-small part of the
  high class from the per-site increment data, with nonpositive site credits; the high sites with
  a large member remain as `HighOneSmallBillOpen`.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Bills
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- The core head row and the members' bills give the head residual. -/
theorem headResidual_of_coreBill (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)
    {τ : ℝ} (h : HeadCoreOpen hc L tab τ) :
    HeadResidualOpen hc L tab (τ + atSites L (memberBill L)) := by
  have hm := removedPhi_sites_bill hc L
  unfold HeadResidualOpen
  unfold HeadCoreOpen at h
  linarith only [h,hm]

/-- The core head row gives the head row, with the members' bills as extra transfer. -/
theorem headRow_of_coreBill (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)
    {τ : ℝ} (h : HeadCoreOpen hc L tab τ) :
    HeadRowOpen hc tab L L.plainScore (τ + atSites L (memberBill L)) :=
  headRow_of_residual hc L tab (headResidual_of_coreBill hc L tab h)

/-- **Open obligation (Proposition `pair:payment` per site, with the members' bills).** -/
def SiteBillOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, siteCharge L (fun _ _ => 0) i + memberBill L i ≤ g i

/-- Low sites (`z < κ₀`) with the members' bills. -/
def LowBillOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (L.trial i).z < (Column.k0:ℝ) → siteCharge L (fun _ _ => 0) i + memberBill L i ≤ g i

/-- Medium sites (`κ₀ ≤ z < f_H`) with the members' bills. -/
def MediumBillOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (Column.k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (Column.fH:ℝ) →
    siteCharge L (fun _ _ => 0) i + memberBill L i ≤ g i

/-- High sites (`z ≥ f_H`) with the members' bills. -/
def HighBillOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (Column.fH:ℝ) ≤ (L.trial i).z → siteCharge L (fun _ _ => 0) i + memberBill L i ≤ g i

theorem bills_of_classes {L : D.Schedules hx} {g : Fin L.m → ℝ} (low : LowBillOpen L g)
    (medium : MediumBillOpen L g) (high : HighBillOpen L g) : SiteBillOpen L g := by
  intro i
  by_cases h1 : (L.trial i).z < (Column.k0:ℝ)
  · exact low i h1
  by_cases h2 : (L.trial i).z < (Column.fH:ℝ)
  · exact medium i (le_of_not_gt h1) h2
  · exact high i (le_of_not_gt h2)

theorem sites_of_bills {L : D.Schedules hx} {g : Fin L.m → ℝ} (h : SiteBillOpen L g) :
    SiteComparisonOpen L (fun i => g i - memberBill L i) := by
  intro i
  have := h i
  simp only
  linarith only [this]

theorem atSites_shiftBill (L : D.Schedules hx) (g : Fin L.m → ℝ) :
    atSites L (fun i => g i - memberBill L i) = atSites L g - atSites L (memberBill L) := by
  unfold atSites
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem gains_shiftBill (hc : IsMetric c) {T : Finset (Label (n+1))} {L : D.Schedules hx}
    {W : Realized L T} {g : Fin L.m → ℝ} {σ τ H D₀ Bs Bl Bp : ℝ}
    (h : SiteGainsOpen hc L W g σ τ H D₀ Bs Bl Bp) :
    SiteGainsOpen hc L W (fun i => g i - memberBill L i) σ (τ + atSites L (memberBill L))
      H D₀ Bs Bl Bp := by
  unfold SiteGainsOpen at h ⊢
  rw [atSites_shiftBill]
  linarith only [h]

/-- **The pair row with the members' bills at the sites.** -/
theorem pairTours_of_bills (hc : IsMetric c) {T : Finset (Label (n+1))} {L : D.Schedules hx}
    {W : Realized L T} {g : Fin L.m → ℝ} {σ τ H D₀ Bs Bl Bp : ℝ}
    (sites : SiteBillOpen L g) (gains : SiteGainsOpen hc L W g σ τ H D₀ Bs Bl Bp) :
    PairToursOpen hc (fun _ _ => 0) L W σ (τ + atSites L (memberBill L)) H D₀ Bs Bl Bp :=
  pairTours_of_sites hc (sites_of_bills sites) (gains_shiftBill hc gains)

/-- The member classes imply the bill classes with the same shares. -/
theorem lowBill_of_member {L : D.Schedules hx} {g : Fin L.m → ℝ} (h : LowMemberOpen L g) :
    LowBillOpen L g := fun i hz => (by linarith [h i hz, memberBill_le_memberCharge L i])

theorem mediumBill_of_member {L : D.Schedules hx} {g : Fin L.m → ℝ} (h : MediumMemberOpen L g) :
    MediumBillOpen L g := fun i h0 h1 =>
  (by linarith [h i h0 h1, memberBill_le_memberCharge L i])

theorem highBill_of_member {L : D.Schedules hx} {g : Fin L.m → ℝ} (h : HighMemberOpen L g) :
    HighBillOpen L g := fun i hz => (by linarith [h i hz, memberBill_le_memberCharge L i])

/-- **Medium class from the site data**, with the draft's credit `-γj/2` (nonpositive). -/
theorem mediumBills_of_data (L : D.Schedules hx) (g : Fin L.m → ℝ)
    (data : ∀ i, (k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (fH:ℝ) → MediumIncrementData L i)
    (hg : ∀ i, (k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (fH:ℝ) →
      -((gamma:ℝ)*smallEx L i/2) ≤ g i) :
    MediumBillOpen L g := fun i h0 h1 =>
  (mediumBills_site L i h0 h1 (data i h0 h1)).trans (hg i h0 h1)

/-- **Open obligation: high sites with a large member** (the draft's §pair:high,
`pair:highmargin`), with the members' bills. -/
def HighOneSmallBillOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (Column.fH:ℝ) ≤ (L.trial i).z → ¬ ((L.trial i).left ≤ (y:ℝ) ∧ (L.trial i).right ≤ (y:ℝ)) →
    siteCharge L (fun _ _ => 0) i + memberBill L i ≤ g i

/-- **High class from its two parts**: two small members from the site data with a nonnegative
share, and the one-small case as the remaining obligation. -/
theorem highBills_of_parts (L : D.Schedules hx) (g : Fin L.m → ℝ)
    (data : ∀ i, (fH:ℝ) ≤ (L.trial i).z → (L.trial i).left ≤ (y:ℝ) →
      (L.trial i).right ≤ (y:ℝ) → TwoSmallIncrementData L i)
    (hg : ∀ i, (fH:ℝ) ≤ (L.trial i).z → (L.trial i).left ≤ (y:ℝ) →
      (L.trial i).right ≤ (y:ℝ) → 0 ≤ g i)
    (one : HighOneSmallBillOpen L g) : HighBillOpen L g := by
  intro i hz
  by_cases h : (L.trial i).left ≤ (y:ℝ) ∧ (L.trial i).right ≤ (y:ℝ)
  · exact (twoSmallBills_site L i hz h.1 h.2 (data i hz h.1 h.2)).trans (hg i hz h.1 h.2)
  · exact one i hz h

end Bills

/-- **The fine-grained open obligations with the removed members' bills at their sites.** As
`MemberFineOpen`, with the three member classes replaced by the bill classes. -/
def BillFineOpen : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    9956 ≤ (K₀.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily (n+1) c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := make D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ R, (L.localPlan R).Full) →
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
        totalScore W hc (m.H s) ≤ 3/2-tourOpt c + m.D s →
        NeededTestOpen L ∧
        ∃ (C : ChildTrees D) (tab : Retention.Table) (lossBudget restoreBudget : ℝ → ℝ)
          (σ τ Bs Bl Bp : ℝ) (gs : Fin L.m → ℝ),
          NeedLossOpen hc hx C ht tab lossBudget ∧
          NeedRestoreOpen hc hx C ht (by omega) tab restoreBudget ∧
          NeedTableOpen tab lossBudget restoreBudget ∧
          PathRowOpen hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) σ ∧
          HeadCoreOpen hc L tab τ ∧
          TourAt c Bs ∧ TourAt c Bl ∧ TourAt c Bp ∧
          LowBillOpen L gs ∧ MediumBillOpen L gs ∧ HighBillOpen L gs ∧
          SiteGainsOpen hc L W gs σ τ (m.H s) (m.D s) Bs Bl Bp

/-- The bill list gives the site list: the bills move from the head row to the sites, exactly. -/
theorem siteFine_of_billFine (h : BillFineOpen) : SiteFineOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,gs,loss,restore,table,path,head,ts,tl,tp,
    lowB,medB,highB,gains⟩ :=
    h large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
      full test middle direct fee site T hT W score
  have sitesB := bills_of_classes lowB medB highB
  obtain ⟨lowS,medS,highS⟩ := classes_of_sites (sites_of_bills sitesB)
  exact ⟨dense,C,tab,lb,rb,σ,τ + atSites L (memberBill L),Bs,Bl,Bp,
    fun i => gs i - memberBill L i,loss,restore,table,path,headRow_of_coreBill hc L tab head,
    ts,tl,tp,lowS,medS,highS,gains_shiftBill hc gains⟩

/-- The member list implies the bill list: nothing is lost by charging the bills. -/
theorem billFine_of_memberFine (h : MemberFineOpen) : BillFineOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,gs,loss,restore,table,path,head,ts,tl,tp,
    lowM,medM,highM,gains⟩ :=
    h large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
      full test middle direct fee site T hT W score
  exact ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,gs,loss,restore,table,path,head,ts,tl,tp,
    lowBill_of_member lowM,mediumBill_of_member medM,highBill_of_member highM,gains⟩

/-- **The draft bound modulo the bill-split obligations.** -/
theorem draft_of_billFine (signed : PaperSignedOpen) (h : BillFineOpen) {n : ℕ}
    {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  draft_of_siteFine signed (siteFine_of_billFine h) hn hc hx

/-- **The integrality gap modulo the bill-split obligations.** -/
theorem gap_of_billFine (signed : PaperSignedOpen) (h : BillFineOpen) :
    integralityRatio Set.univ < advertised :=
  gap_of_siteFine signed (siteFine_of_billFine h)

end Reservations.Assembly
