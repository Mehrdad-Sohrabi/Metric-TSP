import CloudFlexConnectorExact
import CloudWallMate
import CloudSupportFloor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The spoke selector consumes the same physical input as the connectors -/
namespace Reservations.Paper.Spread
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM
open Finset TSPGap Assembly Bands.Schedules
open Manuscript.Sparse.Shore
set_option maxHeartbeats 1100000
set_option Elab.async false
set_option maxRecDepth 14000
set_option quotPrecheck false

abbrev SpokeProgram := Cable.Offer → List (List ℕ)

def forSpokes (select : SpokeProgram) : More := fun p => select (Cable.physical p)

attribute [local irreducible] encList encUnary encNat encPair encRat Cable.physical
theorem forSpokes_time {select : SpokeProgram}
    (tm : ComputableInPolyTime select Cable.offerCode toursEncoding) :
    ComputableInPolyTime (forSpokes select) batchEncoding toursEncoding :=
  by
    unfold forSpokes
    have t := tm.comp Cable.physical_poly
    exact t

noncomputable section

def ConstructsSpokes (select : SpokeProgram) : Prop :=
  ∀ {n : ℕ} {q : Reservations.Prices (n+1)} {x : Vec (n+1)}
    {d : Bands (realCost q) x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T : Finset (Label (n+1))} {W : Realized L T}
    {a : Cable.OldRows.Program},
    Cable.OldRows.Good W a → ∀ (hc : IsMetric (realCost q)) (rx : RationalData x)
      (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
      {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204),
      Emits W hc rx full hT hh (select (input q,a))

variable {n : ℕ} {old : Prices (n+1)} {xs : List ℚ} {z : ℚ}
  {d : Bands (realCost (divided old z)) (edgeVec (n+1) xs)}
  {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
  {L : d.Schedules (Near.feasible_gap hx)} {K T : Finset (Label (n+1))} {W : Realized L T}
  {mate : More}
local notation "c₀" => divided old z
local notation "x₀" => edgeVec (n+1) xs

theorem mate_floor (hc : Reservations.Metric c₀) (rx : RationalData x₀)
    (hn : 3 ≤ n+1) (unit : TSPGap.lpCost (realCost c₀) x₀ = 1)
    (ht : IsKruskal (-(realCost c₀)) K) (full : ∀ R, (L.localPlan R).Full)
    (hT : Bands.Greedy L.priorityKey T) (positive : ∀ i, 0 < (L.trial i).x)
    (produce : ∀ {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204),
      Emits W (metric_gap hc) rx full hT hh (mate (batch (input old,xs))))
    (floor : Floor mate old xs z) :
    let g := Grid.metricData hn (metric_gap hc) (Near.feasible_gap hx) unit ht
    ∀ pay, Manuscript.Sparse.Prices W pay →
      uniform ≤ mateTest W (metric_gap hc) rx pay (g.H d.u) (g.D d.u) := by
  obtain ⟨tour,mem,h,cap⟩ :=
    emitted_mate W (metric_gap hc) rx full hT hn hc unit ht positive produce
  intro g pay pr
  exact (floor tour mem h).trans (cap.trans
    (mateTest_antitone W (metric_gap hc) rx (le_capDue pr) _ _))

local notation "result₀" => constructForest (input old,xs)

attribute [local irreducible] constructForest batch

theorem ConstructsSpokes.paid {select : SpokeProgram} (works : ConstructsSpokes select)
    (hc : Reservations.Metric c₀) (rx : RationalData x₀)
    (norm : (result₀).1.2.2.1 = input c₀)
    (hs : ((result₀).1.2.2.2.2:ℝ) = d.u)
    (v : Built d hx (result₀).2)
    (replay : Execution.mk L T W = Execution.mk v.P v.T v.Q)
    (hn : 3 ≤ n+1) (unit : TSPGap.lpCost (realCost c₀) x₀ = 1)
    (ht : IsKruskal (-(realCost c₀)) K) (full : ∀ R, (L.localPlan R).Full)
    (hT : Bands.Greedy L.priorityKey T) (positive : ∀ i, 0 < (L.trial i).x)
    (floor : Floor (forSpokes select) old xs z) :
    let g := Grid.metricData hn (metric_gap hc) (Near.feasible_gap hx) unit ht
    ∀ pay, Manuscript.Sparse.Prices W pay →
      uniform ≤ mateTest W (metric_gap hc) rx pay (g.H d.u) (g.D d.u) := by
  refine mate_floor (hx:=hx) (mate:=forSpokes select) (W:=W) hc rx hn unit ht full hT positive ?_ floor
  intro h hh
  obtain ⟨eq,good⟩ := Cable.physical_spec (W:=W) (c:=old) (z:=z) hc norm hs v replay
  unfold forSpokes
  have e : Cable.physical (batch (input old,xs)) =
      (input c₀,(Cable.physical (batch (input old,xs))).2) := Prod.ext eq rfl
  rw [e]
  exact works (q:=c₀) (W:=W) good (metric_gap hc) rx full hT hh

end
end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.ConstructsSpokes.paid
#print axioms Reservations.Paper.Spread.forSpokes_time

#print axioms Reservations.Paper.Spread.mate_floor
