import CloudKeepBatchPlan
import CloudWallTours
import CloudExteriorCounter
import Reservations.ProposalNextRate
import Reservations.SiteExtraAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Scored proposals from the actual price batch

The broad listing and the comparison use precisely the same scored rows.
If every emitted tour costs at least the target, the simultaneous-repair
alternative yields the required bound on the sum of expected scores.
-/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime Review.Initial.Access.LowWalls
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option quotPrecheck false

noncomputable def measuredTours : More :=
  fun p => wallTours Exterior.Code.matrix (completeProgram (programData p) true)

section
attribute [local irreducible] encUnary encList encPair encRat encNat programData completeProgram wallTours

theorem measuredTours_time :
    ComputableInPolyTime measuredTours batchEncoding toursEncoding := by
  unfold measuredTours
  exact (wallTours_poly Exterior.Code.matrix_time).comp
    ((completeProgram_poly true).comp programData_time)
end

noncomputable section
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule Bands.Schedules
open Reservations.Exterior.Trees Reservations.Exterior.Exchange Reservations.Exterior.Proposals
open scoped Classical

variable {n : ℕ} {c d : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    (C : ChildTrees (ProjectionBound.band (realCost c) (edgeVec (n+1) xs) s hs))
    {T : Finset (Label (n+1))} (ht : IsKruskal (-(realCost c)) T)
    {b : ShiftMachine.Bundle}
    (v : Built (ProjectionBound.band (realCost c) (edgeVec (n+1) xs) s hs) hx b)
    {rx : RationalData (edgeVec (n+1) xs)}
    {p t l w far : Fin v.P.m → ℝ} {q : Fin v.P.m → Piece (n+1) → ℝ}
local notation "𝔇" => ProjectionBound.band (realCost c) (edgeVec (n+1) xs) s hs
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "𝔽" => portionAt (T:=T) C 𝔼 𝕘 ht
local notation "𝕃" => provided (𝔇) (Near.feasible_gap hx)
local notation "data₀" => ((((input c,s),xs),n),b.1)
local notation "result₀" => constructForest (input d,xs)
local notation "requests" => fundedRequests v.P p q t l w
local notation "𝔅" => Cheap.plan v.P rx
local notation "activeCells" => extraEnabled v.P ((𝔅).en rx)
local notation "requestsAt" => (requests).extraAt ((𝔅).pair rx) (𝔅).inc
local notation "ratesAt" => rateMap (L:=v.P) (revisedRate v.P rx)

attribute [local irreducible] programData batch constructForest completeProgram wallTours wirePlan

private theorem program_eq (a : SweepRoot × Layout) :
    completeProgram a true = (a, true, (wirePlan a).1,(wirePlan a).2) := by
  unfold completeProgram
  cases wirePlan a
  rfl

theorem measuredTours_spec
    (norm : (result₀).1.2.2.1 = input c)
    (shift : (result₀).1.2.2.2.2 = s)
    (history : (result₀).2.1 = b.1)
    (same : v.P = 𝕃) (tree : Flex.ReadsTree C (wirePlan data₀).1)
    (pool : Flex.Measure.ListsPool (requests) (wirePlan data₀).2)
    (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands (𝔇) 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (true,removed b.1) v.P.removals)
    (H : (requests).Selection)
    (ha : H.LowAdditional C ((𝔅).far far) (𝔅).inc ((𝔅).en rx) ((𝔅).pair rx))
    (hp : pairFound v.P C ((𝔅).en rx) ((𝔅).pair rx))
    (hn : 2 ≤ n) (unit : TSPGap.lpCost (realCost c) (edgeVec (n+1) xs) = 1)
    (μ : TreeDist n (internal (edgeVec (n+1) xs))) (entropy : IsMaxEntropyLimit μ)
    (floor : ∀ t ∈ measuredTours (batch (input d,xs)), ∀ htour : MetricTSP.IsTour (n+1) t,
      uniform ≤ cycleCost c htour) :
    ∃ list rows, BroadListing 𝕘 (Near.feasible_gap hx) C ht (activeCells) (requestsAt) (ratesAt)
        list rows ∧
      (∑ R ∈ list.regions, R.price *
        score (Near.feasible_gap hx) μ list.regions list.first list.second list.inner R) ≤
        3 * (3/2-uniform+(Column.precision:ℝ)) := by
  have valid : rateAllowed (L:=v.P) (revisedRate v.P rx) :=
    fun i {U} _ => revised_range v.P rx i U
  have ok : FinalCredit C v.P (requestsAt) (activeCells) :=
    H.extra_valid ((𝔅).en rx) ((𝔅).pair rx) (𝔅).inc ((𝔅).far far) ha hp
  obtain ⟨B,rows,join,answer⟩ :=
    wallTours_spec hc hx C ht v same tree pool low ties routing ok (rate_allowed _ valid)
      Exterior.Code.matrix_counts hn unit μ entropy
  refine ⟨B,rows,join,answer.resolve_right ?_⟩
  rintro ⟨tour,mem,htour,cheap⟩
  have hit : tour ∈ measuredTours (batch (input d,xs)) := by
    rw [measuredTours,programData_batch,norm,shift,history,program_eq]
    exact mem
  exact (not_lt.mpr (floor tour hit htour)) cheap

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.measuredTours_time
#print axioms Reservations.Paper.Keep.Checked.measuredTours_spec
