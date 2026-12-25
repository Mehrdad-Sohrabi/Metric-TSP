import CloudKeepCheckedCorrect
import CloudKeepCheckedRule
import CloudKeepPrepared
import CloudWallLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The complete screened retention agenda from the site history -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime
set_option maxHeartbeats 3400000
set_option maxRecDepth 9800

def sweepBatch (b : Batch) :=
  run ((Proposals.Site.lossCells (inputs b),deck (configured b)),b.1.1)

def execute (z : Program) := sweepBatch (prepareBatch z)

section
attribute [local irreducible] encList encPair encNat encRat encUnary deck
  run configured inputs Proposals.Site.lossCells prepareBatch

theorem sweepBatch_poly : ComputableInPolyTime sweepBatch batchEnc agendaEnc := by
  have X := Proposals.Site.lossCells_poly.comp inputs_poly
  have p := fst runEnc stationEnc
  exact run_poly.comp ((X.prod (deck_poly.comp configured_poly)).prod p.fst')

theorem execute_poly : ComputableInPolyTime execute programEnc agendaEnc :=
  sweepBatch_poly.comp prepareBatch_poly

theorem execute_machine : Machine programEnc agendaEnc execute := compile execute_poly
end

noncomputable section
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule
open scoped Classical
section
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    (C : ChildTrees d) {T : Finset (Label (n+1))} (ht : IsKruskal (-(realCost c)) T)
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    {rx : RationalData (edgeVec (n+1) xs)} {Z : SiteRequests v.P}
    {D : Flex.Sides} {A : List Flex.Sign.Site} {mode : Bool}

local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "𝔽" => portionAt (T:=T) C 𝔼 𝕘 ht

theorem execute_raw
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u)
    (tree : Flex.ReadsTree C D) (sites : Flex.Sign.ListsSites rx Z A)
    (ties : Flex.FirstRule (ofBands d 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    (ok : FinalCredit C v.P (Z.extraAt ((Cheap.plan v.P rx).pair rx) (Cheap.plan v.P rx).inc)
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx)))
    {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    let B := Cheap.plan v.P rx
    let en := extraEnabled v.P (B.en rx)
    let rule := Checked.rule 𝕘 (Near.feasible_gap hx) C v.P ht en (Z.extraAt (B.pair rx) B.inc)
    ∃ row ∈ sweepBatch (((((input c,s),xs),(𝕣).val),b.1),mode,D,A),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ E, E ∈ readFamily (n+1) row.2 ↔ E ∈ (ofBands d 𝕟).sets ∧
        procKeep (edgeVec (n+1) xs) 𝕣 rule z E := by
  let B := Cheap.plan v.P rx
  let en := extraEnabled v.P (B.en rx)
  let a := Z.extraAt (B.pair rx) B.inc
  have hp (E) : (∃ F ∈ removed b.1, SmallCut.members (n+1) F = E) ↔ E ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have marked := sites.marked hp
  have rows := Flex.assemble_spec (prices_correct hc) rfl (hierarchy_clusters hc hs)
    tree marked (hierarchy_cells 𝕟 hc hs) ties routing
  have ready := hierarchy_of_records (T:=T) 𝕟 hc hx C 𝔼 ht 𝕣
    (Flex.offered C v.P 𝕣 en a) rows
  have cards := deck_spec (T:=T) 𝕟 hc hx C 𝔼 v.P ht 𝕣 _ hl v.records (s:=s) ready
  have pass := Proposals.Site.lossCells_spec rfl marked routing (prices_correct hc)
    (hierarchy_clusters hc hs) tree (hierarchy_cells 𝕟 hc hs) ties
  have listed := fun U => (pass U).trans
    (show _ ↔ loss 𝕘 (Near.feasible_gap hx) C v.P ht en U from
      exists_congr fun R => and_congr_right fun h => by rw [h])
  have result := run_covers (T:=T) 𝕟 hc hx C 𝔼 v.P ht 𝕣 _
    (loss 𝕘 (Near.feasible_gap hx) C v.P ht en) hl hs _ listed cards hz
  rw [coverage 𝕘 (Near.feasible_gap hx) C v.P ht en a ok hz.1] at result
  simp only [sweepBatch,configured,inputs,normalize_input,Prim.cities_correct]
  exact result
end

section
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
    let rule := Checked.rule 𝕘 (Near.feasible_gap hx) C v.P ht en
      ((fundedRequests v.P p q t l w).extraAt (B.pair rx) B.inc)
    ∃ row ∈ execute (((((input c,s),xs),(𝕣).val),b.1),mode,D,P),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ E, E ∈ readFamily (n+1) row.2 ↔ E ∈ (ofBands d 𝕟).sets ∧
        procKeep (edgeVec (n+1) xs) 𝕣 rule z E := by
  obtain ⟨A,sites,eq⟩ := (summaries_of_history hc hx v hs).recognized pool low
  simp only [Fin.val_last] at eq
  have result := execute_raw hc hx C ht v hl hs tree sites ties routing ok hz
  simpa only [execute,prepareBatch,sweepBatch,configured,inputs,Fin.val_last,eq] using result

end
end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.execute_spec
#print axioms Reservations.Paper.Keep.Checked.execute_machine
