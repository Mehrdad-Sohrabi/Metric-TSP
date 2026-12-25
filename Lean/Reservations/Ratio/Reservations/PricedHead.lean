import Reservations.Directed
import Reservations.HeadExterior

/-!
# The directed reduction with any priced exterior score

`Direct.Rows` fixes the exterior score of the head row to `directScore`, with debit
`directDebit = c_Q·candidateFee − extCost·directScore`. The next layer, `LinkReduction.Local`,
already accepts any exterior score `q` together with the exterior ledger
`q ≤ 3/2 − tourOpt + precision + extMultiplier·missingMass`. This file adds the same freedom
to the directed layer as new definitions, without changing any existing file:

* `PricedHead.Rows` is `Direct.Rows` with the head debit `c_Q·candidateFee − extCost·q`;
* `PricedHead.Local` is `Directed.Local` with a score `q`, its ledger, and these rows;
* `PricedHead.Needed` reduces to `LinkReduction.Needed`, hence gives the draft bound;
* `Directed.Local` is the case `q = directScore`, so `Directed.Needed` implies
  `PricedHead.Needed` (`of_directed`).

With the nonmixed score `plainScore` (priced under `NeededTest`) the head debit is at most the
draft's nonmixed regional bill (`plain_debit`), whose regional prices fit the exterior term of
the head allowance (`region_exterior_le`). The Direct score does so only under `DirectCovers`.
-/
noncomputable section
namespace Reservations.PricedHead
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3000000
section
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

/-- The totals with an arbitrary exterior score. -/
def summary (a : Direct.Totals) (q : ℝ) : Effective.Summary :=
  ⟨a.shared,a.headSites,a.pathSaving,a.pairSaving,q⟩

/-- `Direct.Rows` with the exterior score `q` in the head row. -/
structure Rows (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (a : Direct.Totals) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (tab : Retention.Table) (q : ℝ) : Prop where
  path : (links.path) ≤
    (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*(links.ledger.midLoss)
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts (Fin.last n) credit) + (cQ:ℝ)*(L.QO + L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c (Fin.last n))
    + atSites L (pathCharge W) - a.pathSaving
    + bill hc D.u L.removals ((summary a q).charges x).pathChildren
    + (R:ℝ)*a.shared
  head : (gamma:ℝ)*(tab.average) + (R:ℝ)*a.shared +
      ((cQ:ℝ)*L.candidateFee - (extCost:ℝ)*q) ≤
    (mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
    (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals ((summary a q).charges x).headChildren
    + a.headSites
  pay : (cQ:ℝ)*(L.tauBill) + a.headSites ≤ atSites L (allowance L) +
    (supply L (Fin.last n) credit) + a.pathSaving + a.pairSaving +
    bill hc D.u L.removals ((summary a q).charges x).spokeChildren

theorem Rows.complete {hc : IsMetric c} {W : Realized L T} {a : Direct.Totals}
    {links : CommonLinks L K₀} {credit : D.Region → Bands.Region.Step (n+1) → ℝ}
    {tab : Retention.Table} {q : ℝ} (h : Rows hc links W a credit tab q) :
    Bounds hc links W (Fin.last n) ((summary a q).charges x) credit tab := by
  refine ⟨h.path,?_,h.pay⟩
  have hh := h.head
  dsimp only [summary,Effective.Summary.charges] at hh ⊢
  linarith only [hh]

/-- `Direct.Rows` are the rows with the Direct score. -/
theorem Rows.of_direct {hc : IsMetric c} {W : Realized L T} {a : Direct.Totals}
    {links : CommonLinks L K₀} {credit : D.Region → Bands.Region.Step (n+1) → ℝ}
    {tab : Retention.Table} (h : Direct.Rows hc links W a credit tab) :
    Rows hc links W a credit tab L.directScore := by
  refine ⟨h.path,?_,h.pay⟩
  have hh := h.head
  rw [L.debit_eq] at hh
  exact hh

/-- `Directed.Local` with a priced exterior score. -/
structure Local (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (H D₀ : ℝ) where
  tab : Retention.Table
  adj : Prescription D
  a : Payments
  credit : D.Region → Bands.Region.Step (n+1) → ℝ
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z
  modify : Modified W hc H D₀ a.add
  q : ℝ
  ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u
  comp : Rows hc (adj.links L hc ht) W (a.amounts W) credit tab q

def Local.project {hc : IsMetric c} {ht : IsKruskal (-c) K₀}
    {W : Realized L T} {H D₀ : ℝ} (a : Local hc ht W H D₀)
    (unit : lpCost c x = 1) (best : TourAt c (3/2 + D₀-totalScore W hc H)) :
    LinkReduction.Local hc K₀ W H D₀ :=
  ⟨Fin.last n,a.tab,a.adj.links L hc ht,(summary (a.a.amounts W) a.q).charges x,a.credit,
    steps W hc a.a.add,fun z hz h => (a.buy z hz h).toLinks hc unit hz,
    funded W best a.modify,steps_cover W hc a.a.add,a.ext,
    Effective.majorized hc (summary (a.a.amounts W) a.q) (a.adj.links L hc ht) a.tab a.credit,
    a.comp.complete⟩

/-- A directed local witness is a priced one with the Direct score. -/
def Local.ofDirected {hc : IsMetric c} {ht : IsKruskal (-c) K₀}
    {W : Realized L T} {H D₀ : ℝ} (a : Directed.Local hc ht W H D₀)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) : Local hc ht W H D₀ :=
  ⟨a.tab,a.adj,a.a,a.credit,a.buy,a.modify,L.directScore,L.direct_ledger hn hc unit,
    Rows.of_direct a.comp⟩

variable (hn : 3 ≤ n+1) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))

/-- The local request of `Directed.Request`, asking for a priced witness. -/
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
    totalScore W hc (m.H s) ≤ 3/2-tourOpt c + m.D s →
    Nonempty (Local hc ht W (m.H s) (m.D s))

theorem request_of_directed (h : Directed.Request hn hc hx unit ht s hs) :
    Request hn hc hx unit ht s hs := by
  intro full test middle direct fee site T hT W score
  obtain ⟨a⟩ := h full test middle direct fee site T hT W score
  exact ⟨Local.ofDirected a (by omega) unit⟩

theorem toLinks (low : 3/2-tourOpt c < (Column.margin:ℝ))
    (h : Request hn hc hx unit ht s hs) : LinkReduction.Request hn hc hx unit ht s hs := by
  let L := make (ProjectionBound.band c x s hs) hx
  obtain ⟨full,middle⟩ := L.hard_case (by omega) hc unit low
  have small := (SiteTest.floor_bound hn hc unit ht L).trans_lt (add_lt_add_left low _)
  have hs' := (L.score_bound (by omega) hc unit).trans_lt low
  intro chosen T hT W _
  obtain ⟨a⟩ := h chosen full middle hs' (L.hard_budget (by omega) hc unit low) small T hT W
    (total_score_le W hn hc unit ht)
  exact ⟨a.project unit (by_score W hn hc unit ht)⟩

end

/-- The priced form of `Directed.Needed`. -/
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

/-- `Directed.Needed` implies the priced form. -/
theorem of_directed (h : Directed.Needed) : Needed := by
  intro n large c x hc hx rc rx unit T ht size tight low ext g s hs event good
  exact request_of_directed (by omega) hc hx unit ht s hs
    (h large c x hc hx rc rx unit T ht size tight low ext s hs event good)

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

end Reservations.PricedHead

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- **The nonmixed head debit.** With the nonmixed score the head debit is at most the draft's
nonmixed regional bill with the root surcharge, with no further hypothesis. -/
theorem plain_debit (hc : IsMetric c) :
    (Column.cQ:ℝ)*H.candidateFee - (Column.extCost:ℝ)*H.plainScore ≤
      (Column.cQ:ℝ)*(H.paperTotal + 2*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n))) := by
  have h := H.ledger_total hc
  linarith only [h]

/-- **The nonmixed ledger.** Under the nonmixed dense test the nonmixed score satisfies the
exterior ledger of `PricedHead.Local`. -/
theorem plain_ext (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (test : H.NeededTest ν) :
    H.plainScore ≤ 3/2-tourOpt c+(Column.precision:ℝ)+
      (Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u :=
  H.exterior_ledger hn hc unit (H.nonmixed_priced ν hν test)

end Reservations.Bands.Schedules
