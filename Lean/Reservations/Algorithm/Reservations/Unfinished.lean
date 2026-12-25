import Reservations.ShiftWeight
import Reservations.ExteriorLedger
import Reservations.LabelLedger

/-!
# Remaining per-shift construction

For an actual scheduled comparison, the proof constructs the common
portions from original adjacencies. It also constructs the hierarchy
used for the exterior test and identifies the missing-mass allowance
on that hierarchy. The open inputs are visible in Local and Needed.
-/
noncomputable section
namespace Reservations.ConstructionStep
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3000000
section
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

structure Local (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (H D₀ : ℝ) where
  tab : Retention.Table
  adj : Prescription D
  a : Prices (n+1)
  credit : D.Region → Bands.Region.Step (n+1) → ℝ
  inc : PairBudget.Gains
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.OnLinks (adj.links L hc ht) tab z
  adv : Advances W H D₀ inc
  cov : Coverage W hc inc a.pairSaving
  priced : L.Priced a.qExt
  maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (Grid.excess x U)
    (adjusted x ((a.items (adj.links L hc ht)).charges L (Fin.last n) credit tab).amount U)
  comp : Bounds hc (adj.links L hc ht) W (Fin.last n) a credit tab

def Local.project {hc : IsMetric c} {ht : IsKruskal (-c) K₀} {W : Realized L T} {H D₀ : ℝ}
    (a : Local hc ht W H D₀) (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    LinkReduction.Local hc K₀ W H D₀ :=
  ⟨Fin.last n,a.tab,a.adj.links L hc ht,a.a,a.credit,a.inc,a.buy,a.adv,a.cov,
    L.exterior_ledger hn hc unit a.priced,a.maj,a.comp⟩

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
  SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
  ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
    LinkReduction.score (m.H s) W ≤ 3/2-tourOpt c + m.D s →
    Nonempty (Local hc ht W (m.H s) (m.D s))

theorem toLinks (low : 3/2-tourOpt c < (Column.margin:ℝ))
    (h : Request hn hc hx unit ht s hs) : LinkReduction.Request hn hc hx unit ht s hs := by
  let L := make (ProjectionBound.band c x s hs) hx
  obtain ⟨full,middle⟩ := L.hard_case (by omega) hc unit low
  have small := (SiteTest.floor_bound hn hc unit ht L).trans_lt (add_lt_add_left low _)
  intro chosen T hT W score
  obtain ⟨a⟩ := h chosen full middle small T hT W score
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

end Reservations.ConstructionStep
