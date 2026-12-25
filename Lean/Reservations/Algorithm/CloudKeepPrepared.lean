import CloudKeepExecute
import CloudKeepHistoryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Retention from the history, attachment tree and positive pool list

For each recorded site we recompute the adjacent components, supplies,
deficits and threshold tests from the metric and LP vector. The only extra
sign list records the sources of positive ordinary requests. -/
namespace Reservations.Paper.Keep
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime
set_option maxHeartbeats 2200000
set_option maxRecDepth 9300

abbrev Program := (SweepRoot × Layout) × Bool × Flex.Sides × Flex.Cells
abbrev planEnc := encPair encBool (encPair Flex.rowsOfSides Flex.nodesCode)
abbrev programEnc := encPair runEnc planEnc

def archive (a : SweepRoot × Layout) : Flex.Measure.Archive :=
  let p := a.1.1.1.1
  ((Prim.cities (normalize p),prices p,a.1.1.2),removed a.2,regions a.1.1.1)

def snapshots (a : SweepRoot × Layout) := Flex.Measure.recover (archive a) (historyRows a.2)

def prepareBatch (z : Program) : Batch :=
  (z.1,z.2.1,z.2.2.1,Flex.Measure.generate z.2.2.2 (snapshots z.1))

def execute (z : Program) := sweepBatch (prepareBatch z)
def inspect (z : Program) := inspectBatch (prepareBatch z)

section
attribute [local irreducible] encUnary encRat encNat encList encPair regions historyRows normalize
attribute [local irreducible] archive snapshots removed prices Flex.Measure.recover Flex.Measure.generate

theorem archive_poly : ComputableInPolyTime archive runEnc Flex.Measure.archiveCode := by
  unfold archive
  have p := fst sweepRootEnc layoutEnc
  have q := p.fst'.fst'.fst'
  have n := Prim.cities_poly.comp (normalize_poly.comp q)
  have v := n.prod ((prices_poly.comp q).prod p.fst'.snd')
  exact v.prod ((removed_poly.comp (snd sweepRootEnc layoutEnc)).prod
    (regions_poly.comp p.fst'.fst'))

theorem snapshots_poly :
    ComputableInPolyTime snapshots runEnc (encList Flex.Measure.evaluationCode) := by
  unfold snapshots
  exact Flex.Measure.recover_poly.comp
    (archive_poly.prod (historyRows_poly.comp (snd sweepRootEnc layoutEnc)))

theorem prepareBatch_poly : ComputableInPolyTime prepareBatch programEnc batchEnc := by
  have p := fst runEnc planEnc
  have f := snd runEnc planEnc
  have g := Flex.Measure.generate_poly.comp (f.snd'.snd'.prod (snapshots_poly.comp p))
  exact p.prod (f.fst'.prod (f.snd'.fst'.prod g))

theorem execute_poly : ComputableInPolyTime execute programEnc agendaEnc :=
  sweepBatch_poly.comp prepareBatch_poly

theorem execute_machine : Machine programEnc agendaEnc execute := compile execute_poly
end

noncomputable section
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule
open scoped Classical
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    (C : ChildTrees d) {T : Finset (Label (n+1))} (ht : IsKruskal (-(realCost c)) T)
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    {rx : RationalData (edgeVec (n+1) xs)} {P : Flex.Cells}
    {p t l w : Fin v.P.m → ℝ} {q : Fin v.P.m → Piece (n+1) → ℝ}
    {D : Flex.Sides} {mode : Bool}

local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "𝔽" => portionAt (T:=T) C 𝔼 𝕘 ht

include hc in
theorem summaries_of_history (hs : (s:ℝ) = d.u) :
    Flex.Measure.Summaries v.P (snapshots ((((input c,s),xs),(𝕣).val),b.1)) := by
  have hk (E) : (∃ F ∈ removed b.1, SmallCut.members (n+1) F = E) ↔ E ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have event (a : ShiftMachine.Event) :
      Flex.Measure.extract (n+1) a = interpret (n+1) a.2.1 a.2.2 := by
    simp only [Flex.Measure.extract,interpret,family,funext (SmallCut.members_decode (n+1))]
  simp only [snapshots,archive,normalize_input,Prim.cities_correct]
  refine Flex.Measure.recover_spec (hierarchy_clusters hc hs) (prices_correct hc) rfl hk ?_ ?_
  · intro a ha
    obtain ⟨i,_,hi⟩ := v.records.sound a ha
    exact ⟨i,(event a).trans hi⟩
  · intro i
    obtain ⟨a,ha,_,hi⟩ := v.records.complete i
    exact ⟨a,ha,(event a).trans hi⟩

theorem execute_spec
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u)
    (tree : Flex.ReadsTree C D)
    (pool : Flex.Measure.ListsPool (fundedRequests v.P p q t l w) P)
    (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands d 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    (ok : FinalCredit C v.P ((fundedRequests v.P p q t l w).extraAt
      ((Cheap.plan v.P rx).pair rx) (Cheap.plan v.P rx).inc)
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx)))
    {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    let B := Cheap.plan v.P rx
    let en := extraEnabled v.P (B.en rx)
    let m := enlarged C v.P en ((fundedRequests v.P p q t l w).extraAt (B.pair rx) B.inc)
    let rule := Witness.rule (T:=T) 𝕟 C 𝔼 𝕘 ht 𝕣
      (WallAudit.Scheduled.enable 𝕘 (Near.feasible_gap hx) C v.P ht en m)
      (pairOnCut (T:=T) 𝕟 C v.P 𝕘 ht)
      (WallAudit.Scheduled.pick 𝕘 (Near.feasible_gap hx) C v.P ht en m)
    ∃ row ∈ execute (((((input c,s),xs),(𝕣).val),b.1),mode,D,P),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ E, E ∈ readFamily (n+1) row.2 ↔ E ∈ (ofBands d 𝕟).sets ∧
        procKeep (edgeVec (n+1) xs) 𝕣 rule z E := by
  obtain ⟨A,sites,eq⟩ := (summaries_of_history hc hx v hs).recognized pool low
  simp only [Fin.val_last] at eq
  have result := execute_raw hc hx C ht v hl hs tree sites ties routing ok hz
  simpa only [execute,prepareBatch,sweepBatch,configured,inputs,Fin.val_last,eq] using result

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.execute_spec
#print axioms Reservations.Paper.Keep.execute_machine
