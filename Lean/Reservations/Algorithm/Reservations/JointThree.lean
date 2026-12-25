import Reservations.JointAdvances
import Reservations.ConnectorVisible
import Reservations.SpokeGain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Three independent tour estimates in the site comparison

At each price shift, the split and later-contact procedures can use
different connector families and different dominating costs. The
spoke procedure is averaged over finitely many threshold cells.
All three gains are relative to the same underlying full-list cost.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K : Finset (Label (n+1))}

structure ConnectorQuote (c x : Vec (n+1)) where
  d : Vec (n+1)
  dominates : ∀ e, c e ≤ d e
  m : ℕ
  k : ℕ
  plan : ConnectorPlanAt x d m k
  price : ℝ
  fits : plan.bounded price

def ConnectorQuote.net (B : ConnectorQuote c x) := B.price - B.plan.gain

theorem ConnectorQuote.tour (B : ConnectorQuote c x)
    (hn : 3 ≤ n+1) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) (unit : lpCost c x = 1) :
    TourAt c (B.net+1/2) :=
  (B.plan.tour hn hc hx unit B.dominates B.fits).mono (le_of_eq (by unfold net;ring))

namespace SpokeInputs
variable {W : Realized L T} (B : SpokeInputs W)

def income :=
  (∑ j ∈ B.levels, ∑ i ∈ B.sites j, Spokes.s7 L (D.s j) (B.weights j) i) -
  (∑ j ∈ B.levels, ∑ i ∈ B.sites j, spendable W i) -
  (∑ j ∈ B.levels, Spokes.budget (D.s j) (B.v j) (B.b j))

theorem honest_income (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) :
    let g := metricData hn hc hx unit ht
    TourAt c (3/2 + g.D D.u - (baseline W (g.H D.u)).full -
      (W.bonus-B.released+B.income/2.70)) := by
  intro g
  obtain ⟨p,tp,paid⟩ := ContactFamily.across W B.levels B.v B.b B.loss B.sites B.weights
    B.partition hn hc unit ht hT B.vnn B.lnn B.cover B.complete
  have low : B.income/2.70 ≤ p := by
    rw [div_le_iff₀ (by norm_num)]
    unfold income
    linarith only [paid]
  apply tp.mono
  dsimp only [baseline,g]
  linarith only [low]

def offers (hc : IsMetric c) (H D₀ : ℝ) (S R : ConnectorQuote c x) : Additional :=
  let front := 1+D₀ - (baseline W H).full - floorPrice L hc
  ⟨front - windowBalance L hc - S.net, front - R.net,
    W.bonus-B.released + B.income/2.70 - floorPrice L hc⟩

theorem modified (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T)
    (S R : ConnectorQuote c x) :
    let g := metricData hn hc hx unit ht
    Modified W hc (g.H D.u) (g.D D.u) (B.offers hc (g.H D.u) (g.D D.u) S R) := by
  intro g
  dsimp only [Modified,improvement,offers]
  refine ⟨fun _ => (S.tour hn hc hx unit).mono ?_, fun _ => (R.tour hn hc hx unit).mono ?_,
    fun _ => (B.honest_income hn hc unit ht hT).mono ?_⟩ <;> exact le_of_eq (by dsimp [g];ring)

end SpokeInputs
#print axioms SpokeInputs.modified
end Reservations.Assembly
