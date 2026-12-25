import Reservations.SiteAssembly
import Reservations.RemovedLeftovers

/-!
# The removed members' exterior prices, charged at their sites

The head row in worker G's residual form (`HeadResidualOpen`, `FineSplit.lean`) contains the
regional prices `Φ(e_R)` of the regions whose own set is removed (`removedPhi`). The head
allowance at remaining children does not pay them. In the draft they are part of the site cost
`V_i^h` (Proposition `head:sum`, Draft line 3704: "count the two removed members' regional
exterior prices"), and Proposition `pair:payment` charges a removed member of excess `e` at most
`c_Q χ (e + min(e,2))` in site units ("by the nonmixed estimate", lines 5676–5680).

This file makes that transfer in Lean:

* `removedPhi_sites`: `c_Q·∑_R removedPhi R ≤ ∑_i s_i·memberCharge_i`, where
  `memberCharge_i = c_Q χ [(e_U + min(e_U,2)) + (e_V + min(e_V,2))]` over the two members `U, V`
  removed at site `i`. A removed member is a child of its site's region, so its arrival price is
  the site price (`sum_removed`), and every removed member is removed at exactly one site.
* `HeadCoreOpen τ`: the head residual without the removed regions' prices.
* `SiteMemberOpen g` and its three rate classes: the per-site comparison with the members'
  exterior charge added, which is the draft's `V_i` (increments plus the two removed members'
  exterior prices against `𝒟(κ_i, E_i) + Y_i`).
* `siteFine_of_memberFine`: the list with these obligations implies `SiteFineOpen`, hence the
  official list (`siteFine_iff_fine`, `fine_iff_final`) and the draft bound
  (`draft_of_memberFine`). The transfer `τ ↦ τ + ∑_i s_i·memberCharge_i`, `g ↦ g − memberCharge`
  is exact, so nothing is lost on the pair side.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Members
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- The removed members' exterior charge at a site, in site units: `c_Q χ (e + min(e,2))` for each
of the two members removed there (the draft's member term of `V_i`, Proposition `pair:payment`). -/
def memberCharge (L : D.Schedules hx) (i : Fin L.m) : ℝ :=
  (cQ:ℝ)*(chi:ℝ)*((Grid.excess x (L.U i) + min (Grid.excess x (L.U i)) 2) +
    (Grid.excess x (L.V i) + min (Grid.excess x (L.V i)) 2))

/-- **The removed regions' prices are the members' charges at their sites.** -/
theorem removedPhi_sites (hc : IsMetric c) (L : D.Schedules hx) :
    (cQ:ℝ)*∑ R : D.Region, L.removedPhi R ≤ atSites L (memberCharge L) := by
  have h := L.removedPhi_le hc
  rw [L.sum_removed hc (fun U => Grid.excess x U + min (Grid.excess x U) 2)] at h
  have hcq : (0:ℝ) ≤ (cQ:ℝ) := by norm_num [cQ]
  calc (cQ:ℝ)*∑ R : D.Region, L.removedPhi R
      ≤ (cQ:ℝ)*((chi:ℝ)*∑ i, L.price i *
          ((Grid.excess x (L.U i) + min (Grid.excess x (L.U i)) 2) +
            (Grid.excess x (L.V i) + min (Grid.excess x (L.V i)) 2))) :=
        mul_le_mul_of_nonneg_left h hcq
    _ = atSites L (memberCharge L) := by
        unfold atSites memberCharge
        rw [mul_sum,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring

/-- The members' charges are nonnegative. -/
theorem memberCharge_nonneg (hc : IsMetric c) (L : D.Schedules hx) (i : Fin L.m) :
    0 ≤ memberCharge L i := by
  have hcq : (0:ℝ) ≤ (cQ:ℝ) := by norm_num [cQ]
  have hchi : (0:ℝ) ≤ (chi:ℝ) := by norm_num [chi,mu,rho]
  have hu := Grid.excess_nn hx (Grid.child_info hc _ (L.U_mem i)).1
  have hv := Grid.excess_nn hx (Grid.child_info hc _ (L.V_mem i)).1
  unfold memberCharge
  have h1 : 0 ≤ Grid.excess x (L.U i) + min (Grid.excess x (L.U i)) 2 :=
    add_nonneg hu (le_min hu (by norm_num))
  have h2 : 0 ≤ Grid.excess x (L.V i) + min (Grid.excess x (L.V i)) 2 :=
    add_nonneg hv (le_min hv (by norm_num))
  positivity

/-- **Open obligation (the head row without the removed regions' prices; worker G).** The head
residual of `HeadResidualOpen` with the term `c_Q·∑ removedPhi` moved to the sites. -/
def HeadCoreOpen (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table) (τ : ℝ) :
    Prop :=
  (gamma:ℝ)*(tab.average) +
    (cQ:ℝ)*∑ R : D.Region, R.price*L.smallPart R -
    ((mu:ℝ)*gamma*(L.exterior) + 2*(gamma:ℝ)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-tourOpt c+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) +
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U))) ≤ τ

/-- The core head row and the members' charges give the head residual. -/
theorem headResidual_of_core (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)
    {τ : ℝ} (h : HeadCoreOpen hc L tab τ) :
    HeadResidualOpen hc L tab (τ + atSites L (memberCharge L)) := by
  have hm := removedPhi_sites hc L
  unfold HeadResidualOpen
  unfold HeadCoreOpen at h
  linarith only [h,hm]

/-- The core head row gives the head row, with the members' charges as extra transfer. -/
theorem headRow_of_core (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)
    {τ : ℝ} (h : HeadCoreOpen hc L tab τ) :
    HeadRowOpen hc tab L L.plainScore (τ + atSites L (memberCharge L)) :=
  headRow_of_residual hc L tab (headResidual_of_core hc L tab h)

/-- **Open obligation (Proposition `pair:payment` per site, the draft's `V_i`).** At every site
the increments and the two removed members' exterior charges cost at most the site allowance
`𝒟(κ_i, E_i)`, the incidence payment `Y_i` and the site's net share `g_i` of the savings. -/
def SiteMemberOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, siteCharge L (fun _ _ => 0) i + memberCharge L i ≤ g i

/-- Low sites (`z < κ₀`) with the members' charges. -/
def LowMemberOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (L.trial i).z < (Column.k0:ℝ) → siteCharge L (fun _ _ => 0) i + memberCharge L i ≤ g i

/-- Medium sites (`κ₀ ≤ z < f_H`) with the members' charges. -/
def MediumMemberOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (Column.k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (Column.fH:ℝ) →
    siteCharge L (fun _ _ => 0) i + memberCharge L i ≤ g i

/-- High sites (`z ≥ f_H`) with the members' charges. -/
def HighMemberOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (Column.fH:ℝ) ≤ (L.trial i).z → siteCharge L (fun _ _ => 0) i + memberCharge L i ≤ g i

/-- The three rate classes give the per-site comparison with the members' charges. -/
theorem members_of_classes {L : D.Schedules hx} {g : Fin L.m → ℝ} (low : LowMemberOpen L g)
    (medium : MediumMemberOpen L g) (high : HighMemberOpen L g) : SiteMemberOpen L g := by
  intro i
  by_cases h1 : (L.trial i).z < (Column.k0:ℝ)
  · exact low i h1
  by_cases h2 : (L.trial i).z < (Column.fH:ℝ)
  · exact medium i (le_of_not_gt h1) h2
  · exact high i (le_of_not_gt h2)

/-- Shifting the shares by the members' charges turns the member comparison into the plain one. -/
theorem sites_of_members {L : D.Schedules hx} {g : Fin L.m → ℝ} (h : SiteMemberOpen L g) :
    SiteComparisonOpen L (fun i => g i - memberCharge L i) := by
  intro i
  have := h i
  simp only
  linarith only [this]

/-- The site sums of the shifted shares. -/
theorem atSites_shift (L : D.Schedules hx) (g : Fin L.m → ℝ) :
    atSites L (fun i => g i - memberCharge L i) = atSites L g - atSites L (memberCharge L) := by
  unfold atSites
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **The savings with the transfer.** Moving the members' charges from the head row to the
sites leaves the savings inequality unchanged. -/
theorem gains_shift (hc : IsMetric c) {T : Finset (Label (n+1))} {L : D.Schedules hx}
    {W : Realized L T} {g : Fin L.m → ℝ} {σ τ H D₀ Bs Bl Bp : ℝ}
    (h : SiteGainsOpen hc L W g σ τ H D₀ Bs Bl Bp) :
    SiteGainsOpen hc L W (fun i => g i - memberCharge L i) σ (τ + atSites L (memberCharge L))
      H D₀ Bs Bl Bp := by
  unfold SiteGainsOpen at h ⊢
  rw [atSites_shift]
  linarith only [h]

/-- **The pair row with the members' charges at the sites.** -/
theorem pairTours_of_members (hc : IsMetric c) {T : Finset (Label (n+1))} {L : D.Schedules hx}
    {W : Realized L T} {g : Fin L.m → ℝ} {σ τ H D₀ Bs Bl Bp : ℝ}
    (sites : SiteMemberOpen L g) (gains : SiteGainsOpen hc L W g σ τ H D₀ Bs Bl Bp) :
    PairToursOpen hc (fun _ _ => 0) L W σ (τ + atSites L (memberCharge L)) H D₀ Bs Bl Bp :=
  pairTours_of_sites hc (sites_of_members sites) (gains_shift hc gains)

end Members

/-- **The fine-grained open obligations with the removed members' prices at their sites (per
hard-case instance).** As `SiteFineOpen`, with the head row replaced by its core
(`HeadCoreOpen`, without `c_Q·∑ removedPhi`) and the three site classes replaced by their member
versions (`LowMemberOpen`, `MediumMemberOpen`, `HighMemberOpen`: the draft's `V_i`). -/
def MemberFineOpen : Prop :=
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
          LowMemberOpen L gs ∧ MediumMemberOpen L gs ∧ HighMemberOpen L gs ∧
          SiteGainsOpen hc L W gs σ τ (m.H s) (m.D s) Bs Bl Bp

/-- The member list gives the site list: the members' charges move from the head row to the
sites, exactly. -/
theorem siteFine_of_memberFine (h : MemberFineOpen) : SiteFineOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,gs,loss,restore,table,path,head,ts,tl,tp,
    lowM,medM,highM,gains⟩ :=
    h large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
      full test middle direct fee site T hT W score
  have sitesM := members_of_classes lowM medM highM
  obtain ⟨lowS,medS,highS⟩ := classes_of_sites (sites_of_members sitesM)
  exact ⟨dense,C,tab,lb,rb,σ,τ + atSites L (memberCharge L),Bs,Bl,Bp,
    fun i => gs i - memberCharge L i,loss,restore,table,path,headRow_of_core hc L tab head,
    ts,tl,tp,lowS,medS,highS,gains_shift hc gains⟩

/-- **The draft bound modulo the member-split obligations.** -/
theorem draft_of_memberFine (signed : PaperSignedOpen) (h : MemberFineOpen) {n : ℕ}
    {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  draft_of_siteFine signed (siteFine_of_memberFine h) hn hc hx

/-- **The integrality gap modulo the member-split obligations.** -/
theorem gap_of_memberFine (signed : PaperSignedOpen) (h : MemberFineOpen) :
    integralityRatio Set.univ < advertised :=
  gap_of_siteFine signed (siteFine_of_memberFine h)

end Reservations.Assembly
