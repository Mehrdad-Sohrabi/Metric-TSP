import CloudWallSelection
import CloudExteriorProposed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Turn exactly the proposals computed from the raw retention data into
a measured regional comparison or a simultaneous repair. -/
namespace Reservations.Paper.Keep
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open Review.Initial.Access.LowWalls
set_option maxHeartbeats 3300000
set_option maxRecDepth 9500
set_option quotPrecheck false

open ComputableInPolyTime

/-- All parity jobs for the proposed simultaneous repairs, using the
same raw input as the retention program. -/
def wallTours (counter : Exterior.Code.Counter) (z : Program) :=
  let q := z.1.1.1
  let p := q.1.1
  let n := Prim.cities (normalize p) - 1
  Exterior.Code.proposalTours counter (p,((n,q.2),prices p,proposals z))

section
attribute [local irreducible] proposals prices normalize Exterior.Code.proposalTours
  encUnary encNat encRat encList encPair

theorem wallTours_poly {counter : Exterior.Code.Counter}
    (time : ComputableInPolyTime counter Exterior.Code.counterEnc encIntBin) :
    ComputableInPolyTime (wallTours counter) programEnc (encList natEncoding) := by
  have q := (fst runEnc planEnc).fst'.fst'
  have p := q.fst'.fst'
  have n := unary_sub' (Prim.cities_poly.comp (normalize_poly.comp p)) (const 1)
  exact (Exterior.Code.proposalTours_time time).comp
    (p.prod ((n.prod q.snd').prod ((prices_poly.comp p).prod proposals_poly)))

theorem wallTours_machine {counter : Exterior.Code.Counter}
    (time : ComputableInPolyTime counter Exterior.Code.counterEnc encIntBin) :
    Machine programEnc (encList natEncoding) (wallTours counter) :=
  compile (wallTours_poly time)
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

variable {rx : RationalData (edgeVec (n+1) xs)} {P : Flex.Cells}
    {p t l w : Fin v.P.m → ℝ} {q : Fin v.P.m → Piece (n+1) → ℝ}
local notation "requests" => fundedRequests v.P p q t l w

open Reservations.Exterior.Trees Reservations.Exterior.Exchange
open Reservations.Exterior.Proposals
theorem wallTours_spec
    (same : v.P = 𝕃) (tree : Flex.ReadsTree C D)
    (pool : Flex.Measure.ListsPool (requests) P) (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands (𝔇) 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    {a : Piece (n+1) → ℝ}
    (ok : FinalCredit C v.P ((requests).extraAt
      ((Cheap.plan v.P rx).pair rx) (Cheap.plan v.P rx).inc)
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx)))
    (ha : ∀ U ∈ v.P.removals, a U ∈ Set.Icc (0:ℝ) 1)
    {counter : Exterior.Code.Counter} (spec : Exterior.Code.Counts counter)
    (hn : 2 ≤ n) (unit : TSPGap.lpCost (realCost c) (edgeVec (n+1) xs) = 1)
    (μ : TreeDist n (internal (edgeVec (n+1) xs))) (entropy : IsMaxEntropyLimit μ) :
    let B := Cheap.plan v.P rx
    let en := extraEnabled v.P (B.en rx)
    let m := (requests).extraAt (B.pair rx) B.inc
    ∃ list rows, BroadListing 𝕘 (Near.feasible_gap hx) C ht en m a list rows ∧
      ((∑ R ∈ list.regions, R.price *
          score (Near.feasible_gap hx) μ list.regions list.first list.second list.inner R) ≤
          3 * (3/2-uniform+(Column.precision:ℝ)) ∨
        ∃ tour ∈ wallTours counter ((full),mode,D,P), ∃ pf : MetricTSP.IsTour (n+1) tour,
          cycleCost c pf < uniform) := by
  obtain ⟨B,rows,H,rep⟩ := proposals_spec hc hx C ht v same tree pool low ties routing ok ha
  have plan := RegionList.plan (broad_valid 𝕘 (Near.feasible_gap hx) C ht _ _ a H)
  have report := Exterior.Code.proposalTours_result spec hn hc (prices_correct hc) (Near.feasible_gap hx)
    unit plan rep μ entropy
  refine ⟨B,rows,H,?_⟩
  simp only [wallTours,normalize_input,Prim.cities_correct,Nat.succ_sub_one]
  exact report

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.wallTours_spec
#print axioms Reservations.Paper.Keep.wallTours_machine
