import CloudBlockActual
import CloudKeepMeasured
import CloudFlexCanonical
import CloudKeepGuided
import Reservations.CloudProvider
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Transport of the common tree through the executed schedule

The simultaneous comparison uses the directions, child tree and
deduplicated requests in the same paid record as the path calculation.
Transporting the execution as a unit leaves the list and score together.
-/
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Laminar Review.Initial.Access.LowWalls
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule Bands.Schedules
open Reservations.Exterior.Trees Reservations.Exterior.Exchange Reservations.Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
set_option quotPrecheck false
noncomputable section
variable {n : ℕ} {xs : List ℚ} {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
    {K T : Finset (Label (n+1))} {rx : RationalData (edgeVec (n+1) xs)}

def Paid.Measured {c : Prices (n+1)} {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
    {L : (ProjectionBound.band (realCost c) (edgeVec (n+1) xs) s hs).Schedules (Near.feasible_gap hx)}
    {W : Realized L T} {hc : Metric c} {ht : IsKruskal (-(realCost c)) K}
    {out : Flex.Sides × Flex.Cells} (A : Paid (hx:=hx) hc W rx ht out) : Prop :=
  let B := Cheap.plan L rx
  let active := extraEnabled L (B.en rx)
  let requests := (fundedRequests L A.p A.q A.t A.l A.w).extraAt (B.pair rx) B.inc
  let rates := rateMap (L:=L) (revisedRate L rx)
  ∃ Q rows, BroadListing (metric_gap hc) (Near.feasible_gap hx) A.C ht active requests rates Q rows ∧
    ∃ ν : TreeDist n (internal (edgeVec (n+1) xs)), IsMaxEntropyLimit ν ∧
      (∑ R ∈ Q.regions, R.price *
        score (Near.feasible_gap hx) ν Q.regions Q.first Q.second Q.inner R) ≤
        3 * (3/2-uniform+(Column.precision:ℝ))

variable {old : Prices (n+1)} {z : ℚ}
local notation "c₀" => divided old z
local notation "result₀" => constructForest (input old,xs)
local notation "s₀" => (result₀).1.2.2.2.2
local notation "data₀" => ((((input c₀,s₀),xs),n),(result₀).2.1)
variable {hs : ((constructForest (input old,xs)).1.2.2.2.2:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
local notation "𝔇" => ProjectionBound.band (realCost c₀) (edgeVec (n+1) xs) s₀ hs
local notation "𝕃" => provided (𝔇) (Near.feasible_gap hx)
local notation "𝕟" => Nat.succ_pos n

attribute [local irreducible] constructForest wirePlan batch measuredTours

theorem Paid.measured
    {W : Realized (𝕃) T} {hc : Metric c₀} {ht : IsKruskal (-(realCost c₀)) K}
    (A : Paid (hx:=hx) hc W rx ht (wirePlan data₀))
    (v : Built (𝔇) hx (result₀).2)
    (hn : 3 ≤ n+1) (norm : (result₀).1.2.2.1 = input c₀)
    (replay : Execution.mk (𝕃) T W = Execution.mk v.P v.T v.Q)
    (unit : TSPGap.lpCost (realCost c₀) (edgeVec (n+1) xs) = 1)
    (floor : Spread.Floor measuredTours old xs z) :
    A.Measured := by
  have same : v.P = 𝕃 := congrArg Execution.schedule replay.symm
  revert A
  change ∀ A : Paid (hx:=hx) hc (Execution.mk (𝕃) T W).realized rx ht (wirePlan data₀),
    A.Measured
  rw [replay]
  intro A
  have hn' : 2 ≤ n := by omega
  obtain ⟨ν₀⟩ := exists_treeDist_of_inTreePolytope hn' (internal_polytope (Near.feasible_gap hx))
  obtain ⟨ν,hν⟩ := exists_maxEntropyLimit hn' ν₀
  obtain ⟨B,rows,joined,measured⟩ :=
    measuredTours_spec hc hx A.C ht v norm rfl rfl same A.tree A.lists A.low
      (Flex.canonical_first _) (Flex.guided _ same)
      A.H A.extra A.found hn' unit ν hν floor
  exact ⟨B,rows,joined,ν,hν,measured⟩

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.Paid.measured
