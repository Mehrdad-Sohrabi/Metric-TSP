import CloudSupportOffers
import Reservations.CloudSupportProvider
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Specializing schedule-parametric estimates to the computed plan

The provider is selected with the computed full schedule. Equality
of the dependent execution records retains the actual priority tree,
the assignment of labels and all indices of the reservation plan.
-/
noncomputable section
namespace Reservations.Paper.Spread
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Finset Bands.Schedules
open Reservations.Assembly
set_option maxHeartbeats 4500000
set_option maxRecDepth 14500

theorem input_rational {k : ℕ} (d : Prices k) : RationalData (realCost d) :=
  fun e => ⟨d e,rfl⟩

theorem array_rational (k : ℕ) (a : List ℚ) : RationalData (edgeVec k a) := by
  intro e
  induction e using Sym2.ind with
  | _ u v => exact ⟨_,edgeVec_mk k a u v⟩

def ProvidedConstruction (more : More) : Prop :=
  ∀ [_choice : Provider], ∀ {n : ℕ} (hn : 3 ≤ n+1) (d : Prices (n+1)),
    Metric d → ∀ a : List ℚ, a.length = (edgePairs (n+1)).length →
    ∀ hx : IsHeldKarpFeasible (edgeVec (n+1) a),
    (∀ e, ¬ e.IsDiag → 0 < edgeVec (n+1) a e) →
    let p := (input d,a)
    let scale := TSPGap.lpCost (realCost d) (edgeVec (n+1) a)
    let result := constructForest p
    let shiftValue := result.1.2.2.2.2
    StageSpec hn ⟨0,by omega⟩ d a hx (stages 0 p) →
    ¬ Christofides.CheapTree d (edgeVec (n+1) a) →
    ∀ (z : ℚ), 0 < z → (z:ℝ) = scale → result.1.2.2.1 = input (divided d z) →
    ∀ (hd : Metric (divided d z))
      (hu : TSPGap.lpCost (realCost (divided d z)) (edgeVec (n+1) a) = 1)
      (K : Prim.Links (n+1)), Prim.Optimal d result.1.2.2.2.1 K →
    ∀ (hK : TSPGap.IsKruskal (-(realCost (divided d z))) K)
      (ok : Qualifies hn hd hx hu hK shiftValue),
    let D := Bands.fromShift (realCost (divided d z)) (edgeVec (n+1) a) shiftValue ok.1
    let L := provided D (Near.feasible_gap hx)
    let g := Grid.metricData hn (metric_gap hd) (Near.feasible_gap hx) hu hK
    ∀ (v : Built D hx result.2), (∀ R, (v.P.localPlan R).Full) →
    1-(Column.margin:ℝ) < ∑ e ∈ K, realCost (divided d z) e →
    RationalData (realCost (divided d z)) → RationalData (edgeVec (n+1) a) →
    ∀ T, ∀ W : Realized L T, Execution.mk L T W = Execution.mk v.P v.T v.Q →
      (∀ R, (L.localPlan R).Full) → (∀ i, 0 < (L.trial i).x) →
      Bands.Greedy L.priorityKey T →
      Grid.totalScore W (metric_gap hd) (g.H D.u) < (Column.margin:ℝ) + g.D D.u →
      offers more d a (uniform * scale) ∨ Nonempty (FiniteRows scale hn (metric_gap hd) hu hK W (offers more d a))

attribute [local irreducible] bothSolve stages constructForest positiveBundle

theorem specialize {more : More} (price : ProvidedConstruction more) :
    Construction more := by
  intro n hn d hd a ha hx pos
  dsimp only
  intro stage cheap z hz hL hout hd' hu K hopt hK ok
  intro v full _ tight test _ _
  by_cases available : offers more d a (uniform * TSPGap.lpCost (realCost d) (edgeVec (n+1) a))
  · exact .inl available
  apply Or.inr
  refine FiniteRows.of_provider full pos v.greedy (lt_of_not_ge test) ?_
  intro choice T W replay positive greedy _ small
  exact (price hn d hd a ha hx pos stage cheap z hz hL hout hd' hu K hopt hK ok v full
    tight (input_rational _) (array_rational _ _) T W replay (provided_full _ _)
    positive greedy small).resolve_left available

theorem priced {more : More} (price : ProvidedConstruction more) : Outstanding more :=
  of_construction (specialize price)

theorem provided_achieves {more : More} (price : ProvidedConstruction more)
    {n : ℕ} (hn : 3 ≤ n) (d : Prices n) (hd : Metric d) :
    Poly.Achieves d (solveMetric more (input d)) :=
  realizes (priced price) hn d hd

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.priced
#print axioms Reservations.Paper.Spread.provided_achieves
