import CloudFlexConnector
import CloudFlexSource

/-! # Connector comparison for the deterministic low assignment -/
namespace Reservations.Paper.Cable
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff
open Manuscript.Sparse Manuscript.Sparse.Shore
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
set_option quotPrecheck false

noncomputable section
open scoped Classical
variable {n : ℕ} {c : Reservations.Prices (n+1)} {xs : List ℚ} {z : ℚ}
  {d : Bands (realCost (ShiftMachine.divided c z)) (edgeVec (n+1) xs)}
  {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
  {L : d.Schedules (Near.feasible_gap hx)} {T : Labels (n+1)} {W : Realized L T}
  {pay : Fin L.m → ℝ}
local notation "p₀" => (input c,xs)
local notation "m₀" => Paper.batch p₀
local notation "a₀" => ShiftMachine.constructForest p₀
local notation "q₀" => ShiftMachine.divided c z

variable [scheduleSource : Reservations.Bands.Schedules.Provider]
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
attribute [local irreducible] ShiftMachine.constructForest physical OldRows.actual

theorem comparisons_cost (hq : Reservations.Metric q₀)
    (hout : a₀.1.2.2.1 = input q₀) (hs : (a₀.1.2.2.2.2:ℝ) = d.u)
    (v : ShiftMachine.Built d hx a₀.2)
    (replay : Execution.mk L T W = Execution.mk v.P v.T v.Q)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (hn : 3 ≤ n+1) (unit : TSPGap.lpCost (realCost q₀) (edgeVec (n+1) xs) = 1)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (floor : ∀ t ∈ comparisons m₀, ∀ ht : MetricTSP.IsTour (n+1) t,
      uniform ≤ cycleCost q₀ ht) :
    uniform ≤ markerCost W pay ∧ uniform ≤ bridgeCost W pay ∧ uniform ≤ spineCost W pay := by
  exact comparisons_bound hq hout hs v replay (Flex.Measure.canonical_owner L)
    hT full hn unit P floor

theorem comparisons_all (hq : Reservations.Metric q₀)
    (hout : a₀.1.2.2.1 = input q₀) (hs : (a₀.1.2.2.2.2:ℝ) = d.u)
    (v : ShiftMachine.Built d hx a₀.2)
    (replay : Execution.mk L T W = Execution.mk v.P v.T v.Q)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (hn : 3 ≤ n+1) (unit : TSPGap.lpCost (realCost q₀) (edgeVec (n+1) xs) = 1)
    (floor : ∀ t ∈ comparisons m₀, ∀ ht : MetricTSP.IsTour (n+1) t,
      uniform ≤ cycleCost q₀ ht) :
    ∀ pay, Reservations.Manuscript.Sparse.Prices W pay →
      uniform ≤ markerCost W pay ∧ uniform ≤ bridgeCost W pay ∧ uniform ≤ spineCost W pay :=
  fun _ P => comparisons_cost hq hout hs v replay hT full hn unit P floor

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.comparisons_cost
#print axioms Reservations.Paper.Cable.comparisons_all
