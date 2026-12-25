import Reservations.FineSplit

/-!
# The pair charges, site by site

`PairToursOpen` (`PaymentSplit.lean`) asks that the pair charges and the two row transfers be
paid by the guaranteed offers and the tour gains. The pair charges are

  `pairCharges = c_Q·tauBill − atSites allowance − supply − childRoom`

with, in Lean:

* `tauBill = ∑_R price(R)·increments(R)`, `increments = ∑_{s ∈ steps} ∑_{v ∈ contributes}
  rise θ v s`: the draft's `c_Q ∑_v I_i(v)` of Proposition `pair:payment` (i), regional;
* `atSites allowance = ∑_i s_i·allowance_i`, the draft's `∑_i s_i 𝒟(κ_i, E_i)` (with the low
  allowance `σ(1−z−θ)` at low sites);
* `supply = payments − atSites outsideCharge`, `payments = ∑_R price(R)·∑_{s ∈ steps}
  (Y_s + ω·b_s)`, `outsideCharge_i = ρ/v·b_i`: the incidence payments, the draft's `Y_i`;
* `childRoom = ∑_{U active} arrival(U)·Child.spoke(e_U)`: the separate allowance on the
  remaining children used by the spokes (Section `sec:spokes`).

Every regional sum is a sum over sites (`Schedules.by_region`), and `ω = ρ/v`, so the supply is
exactly `∑_i s_i·Y_i` (`supply_eq`) and the pair charges are a site sum minus the child room
(`pairCharges_sites`). Following the draft (its proof ends by "regional prices and summing"),
the pair row splits exactly into:

* `SiteComparisonOpen g`: at every site, `c_Q·increment_i − allowance_i − Y_i ≤ g_i`, the
  per-site comparison of Proposition `pair:payment` with the site's net share `g_i` of the
  savings (the draft's case analysis by site class, Sections `pair:proof`–`pair:count`);
* `SiteGainsOpen g`: `∑_i s_i g_i − childRoom + σ + τ` is paid by the guaranteed offers and the
  three tour gains (the draft's `ℛ_att`).

`pairTours_iff_sites` shows the split loses nothing.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Charges
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- The increments at a site: the rises of the contributing vertices of its region at its step
(the draft's `∑_v I_i(v)`). -/
def siteIncrement (L : D.Schedules hx) (i : Fin L.m) : ℝ :=
  ∑ v ∈ (L.localPlan (L.site i)).contributes,
    (L.localPlan (L.site i)).rise Incidence.paperPolicy.θ v (L.step i)

/-- The incidence payment at a site (the draft's `Y_i`, Lemma `lem:inc`), with the regional
missing mass of its region. -/
def siteY (L : D.Schedules hx) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (i : Fin L.m) : ℝ :=
  ((L.localPlan (L.site i)).account hx (credit (L.site i)) (L.step i)).Y Incidence.paperRates
    (L.localPlan (L.site i)).D

/-- The τ-bill is a site sum. -/
theorem tauBill_eq (L : D.Schedules hx) : L.tauBill = atSites L (siteIncrement L) := by
  have h := L.by_region fun R s =>
    R.price * ∑ v ∈ (L.localPlan R).contributes, (L.localPlan R).rise Incidence.paperPolicy.θ v s
  unfold Bands.Schedules.tauBill atSites siteIncrement
  rw [show (∑ i, L.price i * ∑ v ∈ (L.localPlan (L.site i)).contributes,
      (L.localPlan (L.site i)).rise Incidence.paperPolicy.θ v (L.step i)) =
      ∑ i, (L.site i).price * ∑ v ∈ (L.localPlan (L.site i)).contributes,
      (L.localPlan (L.site i)).rise Incidence.paperPolicy.θ v (L.step i) from rfl, h]
  refine sum_congr rfl fun R _ => ?_
  unfold Bands.Region.Schedule.increments
  rw [mul_sum]

/-- The incidence payments are a site sum. -/
theorem payments_sites (L : D.Schedules hx) (r : Fin (n+1))
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) :
    L.payments r credit =
      atSites L (fun i => siteY L credit i +
        Incidence.paperRates.ω * ((L.localPlan (L.site i)).account hx (credit (L.site i))
          (L.step i)).b) := by
  have h := L.by_region fun R s =>
    R.price * (((L.localPlan R).account hx (credit R) s).Y Incidence.paperRates
      (L.localPlan R).D + Incidence.paperRates.ω * ((L.localPlan R).account hx (credit R) s).b)
  unfold Bands.Schedules.payments atSites siteY
  rw [show (∑ i, L.price i * (((L.localPlan (L.site i)).account hx (credit (L.site i))
      (L.step i)).Y Incidence.paperRates (L.localPlan (L.site i)).D +
      Incidence.paperRates.ω * ((L.localPlan (L.site i)).account hx (credit (L.site i))
      (L.step i)).b)) =
      ∑ i, (L.site i).price * (((L.localPlan (L.site i)).account hx (credit (L.site i))
      (L.step i)).Y Incidence.paperRates (L.localPlan (L.site i)).D +
      Incidence.paperRates.ω * ((L.localPlan (L.site i)).account hx (credit (L.site i))
      (L.step i)).b) from rfl, h]
  refine sum_congr rfl fun R _ => ?_
  unfold Incidence.Region.pay
  rw [mul_sum]
  rfl

/-- At a site the incidence mass `b` of its account is the trial's outside mass. -/
theorem account_b (L : D.Schedules hx) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (i : Fin L.m) :
    ((L.localPlan (L.site i)).account hx (credit (L.site i)) (L.step i)).b = (L.trial i).b := by
  have hs : L.step i ∈ (L.localPlan (L.site i)).steps := (L.enum i).2.2
  unfold Bands.Region.Schedule.account
  rw [dite_eq_left hs]
  rfl

/-- **The supply is the sum of the incidence payments** `∑_i s_i·Y_i`: the outside charge
`ρ/v·b_i` cancels the term `ω·b_i` of the payments, since `ω = ρ/v`. -/
theorem supply_eq (L : D.Schedules hx) (credit : D.Region → Bands.Region.Step (n+1) → ℝ) :
    supply L (Fin.last n) credit = atSites L (siteY L credit) := by
  unfold supply
  rw [payments_sites]
  unfold atSites outsideCharge
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [account_b]
  have hω : Incidence.paperRates.ω = (rho:ℝ)/v := by
    change ((rho/v : ℚ) : ℝ) = _
    push_cast
    rfl
  rw [hω]
  ring

/-- The net pair charge at a site: increments against the site allowance and the incidence
payment. -/
def siteCharge (L : D.Schedules hx) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (i : Fin L.m) : ℝ :=
  (cQ:ℝ)*siteIncrement L i - allowance L i - siteY L credit i

/-- **The pair charges, site by site.** -/
theorem pairCharges_sites (hc : IsMetric c) (L : D.Schedules hx)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) :
    pairCharges hc L credit = atSites L (siteCharge L credit) - childRoom hc L := by
  unfold pairCharges
  rw [tauBill_eq,supply_eq]
  unfold atSites siteCharge
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Site prices are nonnegative. -/
theorem sitePrice_nonneg (L : D.Schedules hx) (i : Fin L.m) : 0 ≤ L.price i :=
  (D.positive (L.site i).level).le

/-- **Open obligation (Proposition `pair:payment`, per site).** At every site the increments
cost at most the site allowance `𝒟(κ_i, E_i)` plus the incidence payment `Y_i` plus the site's
net share `g_i` of the savings: `c_Q·∑_v I_i(v) − 𝒟_i − Y_i ≤ g_i`. The draft proves this by
site class: low sites (secondary and primary), two selected assigned members with the fixed
credits, contacts with the split and later-contact trees (worker C), medium and high rates,
one small member at a high site, and the saving near `f_H` (Sections `pair:proof` to
`pair:count`). -/
def SiteComparisonOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, siteCharge L (fun _ _ => 0) i ≤ g i

/-- **Open obligation (the savings `ℛ_att` of Proposition `pair:payment`).** The site shares,
less the spoke allowance on the remaining children, plus the two row transfers, are paid by
the guaranteed offers and the three tour gains. -/
def SiteGainsOpen (hc : IsMetric c) {T : Finset (Label (n+1))} (L : D.Schedules hx)
    (W : Realized L T) (g : Fin L.m → ℝ) (σ τ H D₀ Bs Bl Bp : ℝ) : Prop :=
  atSites L g - childRoom hc L + σ + τ ≤
    allowanceTotal W (guaranteed W hc) + 13.51*tourGain hc W H D₀ Bs +
      1.04*tourGain hc W H D₀ Bl + 2.70*tourGain hc W H D₀ Bp

/-- The per-site comparisons and the savings give the pair arithmetic. -/
theorem pairTours_of_sites (hc : IsMetric c) {T : Finset (Label (n+1))} {L : D.Schedules hx}
    {W : Realized L T} {g : Fin L.m → ℝ} {σ τ H D₀ Bs Bl Bp : ℝ}
    (sites : SiteComparisonOpen L g) (gains : SiteGainsOpen hc L W g σ τ H D₀ Bs Bl Bp) :
    PairToursOpen hc (fun _ _ => 0) L W σ τ H D₀ Bs Bl Bp := by
  have hs : atSites L (siteCharge L (fun _ _ => 0)) ≤ atSites L g :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sites i) (sitePrice_nonneg L i)
  unfold PairToursOpen
  unfold SiteGainsOpen at gains
  rw [pairCharges_sites]
  linarith only [hs,gains]

/-- **The split is exact.** -/
theorem pairTours_iff_sites (hc : IsMetric c) {T : Finset (Label (n+1))} (L : D.Schedules hx)
    (W : Realized L T) (σ τ H D₀ Bs Bl Bp : ℝ) :
    PairToursOpen hc (fun _ _ => 0) L W σ τ H D₀ Bs Bl Bp ↔
      ∃ g : Fin L.m → ℝ, SiteComparisonOpen L g ∧ SiteGainsOpen hc L W g σ τ H D₀ Bs Bl Bp := by
  constructor
  · intro h
    refine ⟨siteCharge L (fun _ _ => 0),fun i => le_rfl,?_⟩
    unfold PairToursOpen at h
    unfold SiteGainsOpen
    rw [pairCharges_sites] at h
    exact h
  · rintro ⟨g,sites,gains⟩
    exact pairTours_of_sites hc sites gains

end Charges

section Classes
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **Open obligation (low sites, `z < κ₀`).** The draft's Sections "Low sites and their
targets", "Secondary sites at low rates", "Primary sites at low rates", "Two selected assigned
members and the fixed credits" and "Contacts and two further pair trees" (the connectors,
worker C): which small members have assignments; directions and head bonuses, or a connector
replacing a final edge. -/
def LowSitesOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (L.trial i).z < (Column.k0:ℝ) → siteCharge L (fun _ _ => 0) i ≤ g i

/-- **Open obligation (medium sites, `κ₀ ≤ z < f_H`).** The draft's Section "Medium rates and
two small members at high rates" for medium rates: one attachment or unused capacity at a small
assigned member. -/
def MediumSitesOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (Column.k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (Column.fH:ℝ) →
    siteCharge L (fun _ _ => 0) i ≤ g i

/-- **Open obligation (high sites, `z ≥ f_H`).** Two small members: the pair saving alone; one
small member: component and path credits and the spoke construction (worker F); the saving near
`f_H` and the four points of the high comparison (Sections "One small member at a high site" to
"Four points for the high comparison"). -/
def HighSitesOpen (L : D.Schedules hx) (g : Fin L.m → ℝ) : Prop :=
  ∀ i, (Column.fH:ℝ) ≤ (L.trial i).z → siteCharge L (fun _ _ => 0) i ≤ g i

/-- The three rate classes give the per-site comparison. -/
theorem sites_of_classes {L : D.Schedules hx} {g : Fin L.m → ℝ} (low : LowSitesOpen L g)
    (medium : MediumSitesOpen L g) (high : HighSitesOpen L g) : SiteComparisonOpen L g := by
  intro i
  by_cases h1 : (L.trial i).z < (Column.k0:ℝ)
  · exact low i h1
  by_cases h2 : (L.trial i).z < (Column.fH:ℝ)
  · exact medium i (le_of_not_gt h1) h2
  · exact high i (le_of_not_gt h2)

/-- Conversely the per-site comparison gives each class. -/
theorem classes_of_sites {L : D.Schedules hx} {g : Fin L.m → ℝ} (h : SiteComparisonOpen L g) :
    LowSitesOpen L g ∧ MediumSitesOpen L g ∧ HighSitesOpen L g :=
  ⟨fun i _ => h i,fun i _ _ => h i,fun i _ => h i⟩

end Classes

end Reservations.Assembly
