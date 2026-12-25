import CloudExteriorProposalSelect
import CloudWallBroad
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Use the very same list for the measured comparison and the
simultaneous repair branch, transporting only the metric equality. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure Paper.Proposals Proposals
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600
variable {n : ℕ} {counter : Counter} {xs costs : List ℚ} {c : Vec (n+1)}
    {d : Bands c (edgeVec (n+1) xs)} {B : Listing d} {L : List Scored}

theorem proposal_result_cost (spec : Counts counter) (hn : 2 ≤ n)
    (cost : edgeVec (n+1) costs = c) (hc : IsMetric c)
    (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (unit : lpCost c (edgeVec (n+1) xs) = 1)
    (plan : Planned B) (rep : OnListing B L)
    (μ : TreeDist n (internal (edgeVec (n+1) xs))) (entropy : IsMaxEntropyLimit μ) :
    let f := Proposals.value c (edgeVec (n+1) xs)
      B.regions (fun R => R.P) B.inner B.parent B.first B.second (fun R => R.price)
    ∃ o : Outcome n, proposals counter ((n,xs),costs,L) = responses o ∧
      ((∑ R ∈ B.regions, R.price * Proposals.expected hx μ R.P (B.inner R)
          (B.parent R) (B.first R) (B.second R)) ≤ 3 * (3/2-uniform+(Column.precision:ℝ)) ∨
        f o.1 o.2.1 o.2.2 < uniform ∧ TourAt c (f o.1 o.2.1 o.2.2)) := by
  subst c
  exact proposal_result spec hn hc hx unit plan rep μ entropy

end Reservations.Exterior.Code

namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Reservations.Exterior Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees Reservations.Exterior.Code
open Paper.Proposals
open MetricTSP (edgeVec)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600
variable {n : ℕ} {c : Vec (n+1)} {xs costs : List ℚ} {counter : Counter}
    (hc : IsMetric c) (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c (edgeVec (n+1) xs) s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
    {B : Listing (ProjectionBound.band c (edgeVec (n+1) xs) s hs)}
    {rows : (ProjectionBound.band c (edgeVec (n+1) xs) s hs).Region → Finset (HeadTripod.Rows C)}
    {L : List Scored}

theorem broad_result (spec : Counts counter) (hn : 2 ≤ n)
    (cost : edgeVec (n+1) costs = c) (unit : lpCost c (edgeVec (n+1) xs) = 1)
    (H : BroadListing hc hx C ht en m a B rows) (rep : OnListing B L)
    (μ : TreeDist n (internal (edgeVec (n+1) xs))) (entropy : IsMaxEntropyLimit μ) :
    let f := Proposals.value c (edgeVec (n+1) xs)
      B.regions (fun R => R.P) B.inner B.parent B.first B.second (fun R => R.price)
    ∃ o : Outcome n, Code.proposals counter ((n,xs),costs,L) = responses o ∧
      ((∑ R ∈ B.regions, R.price * score hx μ B.regions B.first B.second B.inner R) ≤
        3 * (3/2-uniform+(Column.precision:ℝ)) ∨
        f o.1 o.2.1 o.2.2 < uniform ∧ TourAt c (f o.1 o.2.1 o.2.2)) :=
  proposal_result_cost spec hn cost hc hx unit
    (RegionList.plan (broad_valid hc hx C ht en m a H)) rep μ entropy

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Exterior.Code.proposal_result_cost
#print axioms Reservations.Review.Initial.Access.LowWalls.broad_result
