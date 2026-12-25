import Reservations.PairCharges

/-!
# The fine-grained list with the pair row site by site

`SiteFineOpen` is `FineOpen` with the pair arithmetic `PairToursOpen` replaced by its exact
site split (`pairTours_iff_sites`, `sites_of_classes`): per-site comparisons in the three rate
classes of the draft (`LowSitesOpen`, `MediumSitesOpen`, `HighSitesOpen`) and the savings
`SiteGainsOpen`. It is equivalent to `FineOpen` (`siteFine_iff_fine`), hence to the official
list `PaperFinalOpen`.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

/-- **The fine-grained open obligations with the pair row site by site (per hard-case
instance).** As `FineOpen`, with the pair arithmetic replaced by site shares `g` with
`LowSitesOpen g`, `MediumSitesOpen g`, `HighSitesOpen g` (Proposition `pair:payment` by rate
class) and `SiteGainsOpen g` (the savings `ℛ_att`). -/
def SiteFineOpen : Prop :=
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
          HeadRowOpen hc tab L L.plainScore τ ∧
          TourAt c Bs ∧ TourAt c Bl ∧ TourAt c Bp ∧
          LowSitesOpen L gs ∧ MediumSitesOpen L gs ∧ HighSitesOpen L gs ∧
          SiteGainsOpen hc L W gs σ τ (m.H s) (m.D s) Bs Bl Bp

/-- The site split gives the fine-grained list. -/
theorem fine_of_siteFine (h : SiteFineOpen) : FineOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,gs,loss,restore,table,path,head,ts,tl,tp,
    lowS,medS,highS,gains⟩ :=
    h large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
      full test middle direct fee site T hT W score
  exact ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,loss,restore,table,path,head,ts,tl,tp,
    pairTours_of_sites hc (sites_of_classes lowS medS highS) gains⟩

/-- The fine-grained list gives the site split (with the exact site charges as shares). -/
theorem siteFine_of_fine (h : FineOpen) : SiteFineOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,loss,restore,table,path,head,ts,tl,tp,pair⟩ :=
    h large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
      full test middle direct fee site T hT W score
  obtain ⟨gs,sites,gains⟩ := (pairTours_iff_sites hc L W σ τ _ _ Bs Bl Bp).mp pair
  obtain ⟨lowS,medS,highS⟩ := classes_of_sites sites
  exact ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,gs,loss,restore,table,path,head,ts,tl,tp,
    lowS,medS,highS,gains⟩

/-- **The site split is exact.** -/
theorem siteFine_iff_fine : SiteFineOpen ↔ FineOpen :=
  ⟨fine_of_siteFine,siteFine_of_fine⟩

/-- **The draft bound modulo the site-split obligations.** -/
theorem draft_of_siteFine (signed : PaperSignedOpen) (h : SiteFineOpen) {n : ℕ} {c x : Vec n}
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  draft_of_fine signed (fine_of_siteFine h) hn hc hx

/-- **The integrality gap modulo the site-split obligations.** -/
theorem gap_of_siteFine (signed : PaperSignedOpen) (h : SiteFineOpen) :
    integralityRatio Set.univ < advertised :=
  gap_of_fine signed (fine_of_siteFine h)

section Average
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- The priced head row without its table term `γ·tab.average`. -/
def headRest (hc : IsMetric c) (L : D.Schedules hx) (q : ℝ) : ℝ :=
  ((cQ:ℝ)*L.candidateFee - (extCost:ℝ)*q) -
    ((mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-tourOpt c+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

/-- The table enters the head row only through `γ·tab.average`. -/
theorem headBillAt_avg (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table) (q : ℝ) :
    PricedHead.headBillAt hc L tab q = (gamma:ℝ)*tab.average + headRest hc L q := by
  unfold PricedHead.headBillAt headRest
  ring

/-- **Open obligation (the head row at a bound `a` on the table average; worker G).** With the
table from worker A's fit (`tab.average ≤ X + ε`), the head row only needs `a = X + ε`. -/
def HeadRowAvgOpen (hc : IsMetric c) (L : D.Schedules hx) (q a τ : ℝ) : Prop :=
  (gamma:ℝ)*a + headRest hc L q ≤ τ

/-- A bound on the table average and the head row at that bound give the head row. -/
theorem headRow_of_avg (hc : IsMetric c) (L : D.Schedules hx) {tab : Retention.Table}
    {q a τ : ℝ} (hav : tab.average ≤ a) (h : HeadRowAvgOpen hc L q a τ) :
    HeadRowOpen hc tab L q τ := by
  have hg : 0 ≤ (gamma:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)
  have hm := mul_le_mul_of_nonneg_left hav hg
  unfold HeadRowOpen
  unfold HeadRowAvgOpen at h
  rw [headBillAt_avg]
  linarith only [hm,h]

end Average

end Reservations.Assembly
