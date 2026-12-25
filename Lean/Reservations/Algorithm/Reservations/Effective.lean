import Reservations.ChildIntervals
import Reservations.Unfinished

/-!
# Removing the remaining-child envelope assumption

The whole path price, the terminal price, the head price and the spent
spoke allowance are now fixed functions of the actual excess. The proof
works at real excesses, including at zero, all internal knots and above
the final tabulated endpoint.
-/
noncomputable section
namespace Reservations.Effective
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3000000

structure Summary where
  shared : ℝ
  headSites : ℝ
  pathSaving : ℝ
  pairSaving : ℝ
  qExt : ℝ

def Summary.charges {n : ℕ} (a : Summary) (x : Vec n) : Prices n where
  shared := a.shared
  headSites := a.headSites
  pathSaving := a.pathSaving
  pairSaving := a.pairSaving
  qExt := a.qExt
  pathChildren U := Child.path (Grid.excess x U)
  headChildren U := Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)
  spokeChildren U := Child.spoke (Grid.excess x U)

section
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

theorem majorized (hc : IsMetric c) (s : Summary) (links : CommonLinks L K₀)
    (tab : Retention.Table) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (U : Piece (n+1)) (hu : U ∈ active hc D.u L.removals) :
    Envelope.Majorized (Grid.excess x U)
      (adjusted x (((s.charges x).items links).charges L (Fin.last n) credit tab).amount U) :=
  Child.all (excess_nn hx (mem_filter.mp hu).1)

structure Local (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (H D₀ : ℝ) where
  tab : Retention.Table
  adj : Prescription D
  a : Summary
  credit : D.Region → Bands.Region.Step (n+1) → ℝ
  inc : PairBudget.Gains
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.OnLinks (adj.links L hc ht) tab z
  adv : Advances W H D₀ inc
  cov : Coverage W hc inc a.pairSaving
  priced : L.Priced a.qExt
  comp : Bounds hc (adj.links L hc ht) W (Fin.last n) (a.charges x) credit tab

def Local.previous {hc : IsMetric c} {ht : IsKruskal (-c) K₀} {W : Realized L T} {H D₀ : ℝ}
    (a : Local hc ht W H D₀) : ConstructionStep.Local hc ht W H D₀ :=
  ⟨a.tab,a.adj,a.a.charges x,a.credit,a.inc,a.buy,a.adv,a.cov,a.priced,
    majorized hc a.a (a.adj.links L hc ht) a.tab a.credit,a.comp⟩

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

theorem reduce (build : Needed) : ConstructionStep.Needed := by
  intro n large c x hc hx rc rx unit T ht size tight low ext g s hs event good full price middle site T' hT' W score
  obtain ⟨a⟩ := build large c x hc hx rc rx unit T ht size tight low ext s hs event good
    full price middle site T' hT' W score
  exact ⟨a.previous⟩

variable {n : ℕ} {c x : Vec n}

theorem draft (h : Needed) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    DraftTour c x := ConstructionStep.draft (reduce h) hn hc hx

theorem gap (h : Needed) : integralityRatio Set.univ < advertised :=
  ConstructionStep.gap (reduce h)

end Reservations.Effective
