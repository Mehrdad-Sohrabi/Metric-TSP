import Reservations.ProjectionBound
import Reservations.LinkBounds
import Reservations.LinkOffer

/-!
# Reduction to the common-link and comparison constructions

It suffices to handle a hard normalized rational instance and the actual
schedule at one of the regular shifts satisfying the integral criterion.
The incidence and interval inequalities, the choice of common portions,
both fixed credits and both base tours are theorems. The remaining
comparison and graph-construction inputs are recorded in Local below.
-/
noncomputable section
namespace Reservations.LinkReduction
open Finset Classical TSPGap RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3000000
section
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}

structure Local (hc : IsMetric c) (K₀ : Finset (Label n)) (W : Realized L T) (H D₀ : ℝ) where
  r : Fin n
  tab : Retention.Table
  links : CommonLinks L K₀
  a : Prices n
  credit : D.Region → Bands.Region.Step n → ℝ
  inc : PairBudget.Gains
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.OnLinks links tab z
  adv : Advances W H D₀ inc
  cov : Coverage W hc inc a.pairSaving
  ext : a.qExt ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u
  maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (Grid.excess x U)
    (adjusted x ((a.items links).charges L r credit tab).amount U)
  comp : Bounds hc links W r a credit tab

def Local.project {hc : IsMetric c} {W : Realized L T} {H D₀ : ℝ}
    (a : Local hc K₀ W H D₀) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀) :
    ProjectionBound.Local hc K₀ W H D₀ :=
  ⟨a.r,a.tab,a.a.items a.links,a.credit,a.inc,
    fun z hz h => (a.buy z hz h).priced hc unit ht,a.adv,a.cov,a.ext,a.maj,a.comp.reduced⟩

def score (H : ℝ) (W : Realized L T) := (u:ℝ)*H + ∑ i, max 0 (W.gain i)

theorem score_bound (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) :
    let m := metricData hn hc hx unit ht
    score (m.H D.u) W ≤ 3/2-tourOpt c + m.D D.u := by
  intro m
  have h := tourOpt_le hc (W.positive_part hn hc unit ht)
  unfold score
  dsimp only [m]
  linarith only [h]

theorem target_of_score (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T)
    (h : let m := metricData hn hc hx unit ht
         (Column.margin:ℝ) + m.D D.u ≤ score (m.H D.u) W) : DraftTour c x := by
  apply strict_of_uniform hc hx
  rw [unit,mul_one]
  apply (W.positive_part hn hc unit ht).mono
  dsimp only [score,uniform] at h ⊢
  linarith only [h]

variable (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))

def Request : Prop :=
  let D := ProjectionBound.band c x s hs
  let L := make D hx
  let m := metricData hn hc hx unit ht
  (∀ R, (L.localPlan R).Full) →
  ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
    score (m.H s) W ≤ 3/2-tourOpt c + m.D s →
    Nonempty (Local hc K₀ W (m.H s) (m.D s))

end
def Needed : Prop :=
  ∀ {n : ℕ} (large : 9957 ≤ n) (c x : Vec n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (T : Finset (Label n)) (ht : IsKruskal (-c) T),
    9956 ≤ (T.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ T, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily n c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ T, c e) →
      Request (by omega) hc hx unit ht s hs

theorem reduce (work : Needed) : ProjectionBound.Needed := by
  intro n large c x hc hx rc rx unit T ht size tight low ext g s hs event good full T' hT' W
  obtain ⟨a⟩ := work large c x hc hx rc rx unit T ht size tight low ext s hs event good
    full T' hT' W (score_bound (by omega) hc unit ht W)
  exact ⟨a.project unit ht⟩

variable {n : ℕ} {c x : Vec n}

theorem draft (work : Needed) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    DraftTour c x := ProjectionBound.draft (reduce work) hn hc hx

theorem gap (work : Needed) : integralityRatio Set.univ < advertised :=
  ProjectionBound.gap (reduce work)

end Reservations.LinkReduction
