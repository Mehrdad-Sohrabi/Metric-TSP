import CloudFlexStaticChecked
import CloudJointConnectors
import PaperContest
import Reservations.CloudSupportProvider
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Four physical connector tours from the common construction record

Each input uses the same normalized matrix, shift, coverage record,
incidence tree and table as the assembly estimate. The site order is
computed from those records, before any of the three filters is applied.
-/
namespace Reservations.Paper.Cable
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff
open Manuscript.Sparse Manuscript.Sparse.Shore
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
set_option quotPrecheck false

def manual (p : Paper.Batch) : OldRows.Manual :=
  let z := p.2.1.1
  let a := z.1.2.2.1
  ((((a,z.1.2.2.2.2),p.1.2),Prim.cities (normalize a) - 1),z.2)

def physical (p : Paper.Batch) : Offer := ((manual p).1.1.1.1,OldRows.actual (manual p))

def comparisons (p : Paper.Batch) := connectors (physical p)

section
attribute [local irreducible] encUnary encList encPair encNat encRat encBool
attribute [local irreducible] normalize Prim.cities OldRows.actual connectors

theorem manual_poly : ComputableInPolyTime manual Paper.batchEncoding OldRows.manualCode := by
  have z := (snd suppliedEncoding (encPair recordEnc agendaEnc)).fst'.fst'
  have q := z.fst'.snd'.snd'
  have k := unary_sub' (Prim.cities_poly.comp (normalize_poly.comp q.fst')) (const 1)
  have a := (fst suppliedEncoding (encPair recordEnc agendaEnc)).snd'
  exact (((q.fst'.prod q.snd'.snd').prod a).prod (unary_to_binary.comp k)).prod z.snd'

theorem physical_poly :
    ComputableInPolyTime physical Paper.batchEncoding offerCode :=
  manual_poly.fst'.fst'.fst'.fst'.prod (OldRows.actual_poly.comp manual_poly)

theorem comparisons_poly :
    ComputableInPolyTime comparisons Paper.batchEncoding toursEncoding :=
  connectors_poly.comp physical_poly

end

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

attribute [local irreducible] ShiftMachine.constructForest physical OldRows.actual

theorem manual_eq (hout : a₀.1.2.2.1 = input q₀) :
    manual m₀ = ((((input q₀,a₀.1.2.2.2.2),xs),n),a₀.2) := by
  simp only [manual,Paper.batch,Paper.stages,Paper.run,hout,normalize_input,Prim.cities_correct,
    Nat.add_sub_cancel]

theorem physical_spec (hq : Reservations.Metric q₀)
    (hout : a₀.1.2.2.1 = input q₀) (hs : (a₀.1.2.2.2.2:ℝ) = d.u)
    (v : ShiftMachine.Built d hx a₀.2)
    (replay : Execution.mk L T W = Execution.mk v.P v.T v.Q) :
    (physical m₀).1 = input q₀ ∧ OldRows.Good W (physical m₀).2 := by
  rw [physical,manual_eq hout]
  refine ⟨rfl,?_⟩
  change OldRows.Good (Execution.mk L T W).realized _
  rw [replay]
  exact OldRows.actual_spec hq hs v

theorem comparisons_bound (hq : Reservations.Metric q₀)
    (hout : a₀.1.2.2.1 = input q₀) (hs : (a₀.1.2.2.2.2:ℝ) = d.u)
    (v : ShiftMachine.Built d hx a₀.2)
    (replay : Execution.mk L T W = Execution.mk v.P v.T v.Q)
    (own : Flex.Measure.FirstOwner L)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (hn : 3 ≤ n+1) (unit : TSPGap.lpCost (realCost q₀) (edgeVec (n+1) xs) = 1)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (floor : ∀ t ∈ comparisons m₀, ∀ ht : MetricTSP.IsTour (n+1) t,
      uniform ≤ cycleCost q₀ ht) :
    uniform ≤ markerCost W pay ∧ uniform ≤ bridgeCost W pay ∧ uniform ≤ spineCost W pay := by
  obtain ⟨eq,ok⟩ := physical_spec hq hout hs v replay
  refine connectors_cost ok own (ShiftMachine.metric_gap hq) hT full (by omega) unit hq rfl P ?_
  rw [← eq,Prod.mk.eta]
  exact floor

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.physical_spec
#print axioms Reservations.Paper.Cable.comparisons_poly
#print axioms Reservations.Paper.Cable.comparisons_bound
