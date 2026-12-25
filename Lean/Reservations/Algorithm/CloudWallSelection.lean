import CloudWallLP
import CloudKeepPrepared
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Extract the scored list from precisely the input of the retention
program. Both programs use the same schedule, source flags, metric,
LP vector, designated root, geometric level, and attachment pairs. -/
namespace Reservations.Paper.Keep
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open Review.Initial.Access.LowWalls
set_option maxHeartbeats 650000
set_option maxRecDepth 9500
set_option quotPrecheck false

def proposalBatch (b : Batch) := Proposals.Site.produce SmallCut.solve (inputs b)
def proposals (p : Program) := proposalBatch (prepareBatch p)

section
attribute [local irreducible] encList encPair encRat encNat encUnary SmallCut.solve
  Proposals.Site.produce inputs prepareBatch

theorem proposalBatch_poly :
    ComputableInPolyTime proposalBatch batchEnc (encList Proposals.scoredCode) :=
  ranked_poly.comp inputs_poly

attribute [local irreducible] proposalBatch

theorem proposals_poly :
    ComputableInPolyTime proposals programEnc (encList Proposals.scoredCode) :=
  proposalBatch_poly.comp prepareBatch_poly

theorem proposals_machine : Machine programEnc (encList Proposals.scoredCode) proposals :=
  compile proposals_poly

end

noncomputable section
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule Bands.Schedules
open scoped Classical
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    (C : ChildTrees (ProjectionBound.band (realCost c) (edgeVec (n+1) xs) s hs))
    {T : Finset (Label (n+1))} (ht : IsKruskal (-(realCost c)) T)
    {b : ShiftMachine.Bundle}
    (v : Built (ProjectionBound.band (realCost c) (edgeVec (n+1) xs) s hs) hx b)
    {D : Flex.Sides} {mode : Bool} {A : List Flex.Sign.Site}

local notation "𝔇" => ProjectionBound.band (realCost c) (edgeVec (n+1) xs) s hs
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "𝔽" => portionAt (T:=T) C 𝔼 𝕘 ht
local notation "𝕃" => provided (𝔇) (Near.feasible_gap hx)
local notation "full" => ((((input c,s),xs),n),b.1)

theorem proposalBatch_spec
    (same : v.P = 𝕃) (tree : Flex.ReadsTree C D)
    (ties : Flex.FirstRule (ofBands (𝔇) 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    {en : Piece (n+1) → Prop} {m a : Piece (n+1) → ℝ}
    (mark : Flex.Marked v.P en m (removed b.1,Flex.Sign.flags n A))
    (ok : FinalCredit C v.P m en) (ha : ∀ U ∈ v.P.removals, a U ∈ Set.Icc (0:ℝ) 1) :
    ∃ B rows, BroadListing 𝕘 (Near.feasible_gap hx) C ht en m a B rows ∧
      Proposals.OnListing B (proposalBatch ((full),mode,D,A)) := by
  rw [same] at routing mark ok ha
  have level : (s:ℝ) = (𝔇).u := rfl
  have report := ranked_correct 𝕘 (Near.feasible_gap hx) C ht en m a
    (prices_correct hc) rfl (hierarchy_clusters hc level) tree mark
    (hierarchy_cells 𝕟 hc level) ties routing ok ha
  simpa only [proposalBatch,inputs,normalize_input,Prim.cities_correct,Fin.val_last] using report

variable {rx : RationalData (edgeVec (n+1) xs)} {P : Flex.Cells}
    {p t l w : Fin v.P.m → ℝ} {q : Fin v.P.m → Piece (n+1) → ℝ}
local notation "requests" => fundedRequests v.P p q t l w

theorem proposals_spec
    (same : v.P = 𝕃) (tree : Flex.ReadsTree C D)
    (pool : Flex.Measure.ListsPool (requests) P) (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands (𝔇) 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    {a : Piece (n+1) → ℝ}
    (ok : FinalCredit C v.P ((requests).extraAt
      ((Cheap.plan v.P rx).pair rx) (Cheap.plan v.P rx).inc)
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx)))
    (ha : ∀ U ∈ v.P.removals, a U ∈ Set.Icc (0:ℝ) 1) :
    let B := Cheap.plan v.P rx
    let en := extraEnabled v.P (B.en rx)
    let m := (requests).extraAt (B.pair rx) B.inc
    ∃ list rows, BroadListing 𝕘 (Near.feasible_gap hx) C ht en m a list rows ∧
      Proposals.OnListing list (proposals ((full),mode,D,P)) := by
  have level : (s:ℝ) = (𝔇).u := rfl
  obtain ⟨sites,h,eq⟩ := (summaries_of_history hc hx v level).recognized pool low
  have rem (E) : (∃ F ∈ removed b.1, SmallCut.members (n+1) F = E) ↔ E ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have result := proposalBatch_spec hc hx C ht v same tree ties routing (h.marked rem) ok ha
  simp only [Fin.val_last] at eq
  simpa only [proposals,prepareBatch,proposalBatch,inputs,Fin.val_last,eq] using result

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.proposals_poly
#print axioms Reservations.Paper.Keep.proposals_machine
#print axioms Reservations.Paper.Keep.proposals_spec
