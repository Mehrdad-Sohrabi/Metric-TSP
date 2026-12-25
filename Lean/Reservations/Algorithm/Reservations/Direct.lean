import Reservations.RegionalChoice
import Reservations.Effective

/-!
# Common-link reduction with the exterior variable computed from the schedule

This alternative to Effective uses its actual child envelopes. The
exterior score is a function of the LP and the schedule, with no matrix
certificate or existential regional-price hypothesis. Its debit remains
in the head comparison. The open graph inputs are recorded in Local and
Needed.
-/
noncomputable section
namespace Reservations.Direct
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3000000
section
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

structure Totals where
  shared : ℝ
  headSites : ℝ
  pathSaving : ℝ
  pairSaving : ℝ

def Totals.priced (a : Totals) (L : D.Schedules hx) : Effective.Summary :=
  ⟨a.shared,a.headSites,a.pathSaving,a.pairSaving,L.directScore⟩

def Totals.charges (a : Totals) (L : D.Schedules hx) := (a.priced L).charges x

structure Rows (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (a : Totals) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (tab : Retention.Table) : Prop where
  path : (links.path) ≤
    (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*(links.ledger.midLoss)
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts (Fin.last n) credit) + (cQ:ℝ)*(L.QO + L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c (Fin.last n))
    + atSites L (pathCharge W) - a.pathSaving + bill hc D.u L.removals (a.charges L).pathChildren
    + (R:ℝ)*a.shared
  head : (gamma:ℝ)*(tab.average) + (R:ℝ)*a.shared + L.directDebit ≤
    (mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
    (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals (a.charges L).headChildren + a.headSites
  pay : (cQ:ℝ)*(L.tauBill) + a.headSites ≤ atSites L (allowance L) + (supply L (Fin.last n) credit) +
    a.pathSaving + a.pairSaving + bill hc D.u L.removals (a.charges L).spokeChildren

theorem Rows.complete {hc : IsMetric c} {W : Realized L T} {a : Totals} {links : CommonLinks L K₀}
    {credit : D.Region → Bands.Region.Step (n+1) → ℝ} {tab : Retention.Table}
    (h : Rows hc links W a credit tab) :
    Bounds hc links W (Fin.last n) (a.charges L) credit tab := by
  refine ⟨h.path,?_,h.pay⟩
  have hh := h.head
  rw [L.debit_eq] at hh
  dsimp only [Totals.charges,Totals.priced,Effective.Summary.charges] at hh ⊢
  linarith only [hh]

structure Local (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (H D₀ : ℝ) where
  tab : Retention.Table
  adj : Prescription D
  a : Totals
  credit : D.Region → Bands.Region.Step (n+1) → ℝ
  inc : PairBudget.Gains
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.OnLinks (adj.links L hc ht) tab z
  adv : Advances W H D₀ inc
  cov : Coverage W hc inc a.pairSaving
  comp : Rows hc (adj.links L hc ht) W a credit tab

def Local.project {hc : IsMetric c} {ht : IsKruskal (-c) K₀} {W : Realized L T} {H D₀ : ℝ}
    (a : Local hc ht W H D₀) (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    LinkReduction.Local hc K₀ W H D₀ :=
  ⟨Fin.last n,a.tab,a.adj.links L hc ht,a.a.charges L,a.credit,a.inc,a.buy,a.adv,a.cov,
    L.direct_ledger hn hc unit,
    Effective.majorized hc (a.a.priced L) (a.adj.links L hc ht) a.tab a.credit,a.comp.complete⟩

variable (hn : 3 ≤ n+1) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))

def Request : Prop :=
  let D := ProjectionBound.band c x s hs
  let L := make D hx
  let m := metricData hn hc hx unit ht
  (∀ R, (L.localPlan R).Full) →
  L.exteriorTest < (Column.margin:ℝ) →
  L.middleMass < 1/128 →
  L.directScore < (Column.margin:ℝ) →
  L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
  SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
  ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
    LinkReduction.score (m.H s) W ≤ 3/2-tourOpt c + m.D s →
    Nonempty (Local hc ht W (m.H s) (m.D s))

theorem toLinks (low : 3/2-tourOpt c < (Column.margin:ℝ))
    (h : Request hn hc hx unit ht s hs) : LinkReduction.Request hn hc hx unit ht s hs := by
  let L := make (ProjectionBound.band c x s hs) hx
  obtain ⟨full,middle⟩ := L.hard_case (by omega) hc unit low
  have small := (SiteTest.floor_bound hn hc unit ht L).trans_lt (add_lt_add_left low _)
  have hs' := (L.score_bound (by omega) hc unit).trans_lt low
  intro chosen T hT W score
  obtain ⟨a⟩ := h chosen full middle hs' (L.hard_budget (by omega) hc unit low) small T hT W score
  exact ⟨a.project (by omega) unit⟩

end
def Needed : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (T : Finset (Label (n+1))) (ht : IsKruskal (-c) T),
    9956 ≤ (T.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ T, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily (n+1) c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ T, c e) →
      Request (by omega) hc hx unit ht s hs

theorem reduce (h : Needed) : LinkReduction.Needed := by
  intro n large c x hc hx rc rx unit T ht size tight low ext g s hs event good
  cases n with
  | zero => omega
  | succ n =>
    exact toLinks (by omega) hc hx unit ht s hs low
      (h (by omega) c x hc hx rc rx unit T ht size tight low ext s hs event good)

variable {n : ℕ} {c x : Vec n}

theorem draft (h : Needed) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    DraftTour c x := LinkReduction.draft (reduce h) hn hc hx

theorem gap (h : Needed) : integralityRatio Set.univ < advertised :=
  LinkReduction.gap (reduce h)

end Reservations.Direct
