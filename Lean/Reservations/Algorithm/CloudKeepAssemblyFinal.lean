import CloudKeepSignedPrice
import CloudKeepMeasuredReplay
import CloudExteriorBranch
import Reservations.CloudAchievedPurchased
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Laminar Review.Initial.Access.LowWalls
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule Bands.Schedules
open DirectedLP ChainWalls Purchase.Offer.Diagram
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 16000
set_option quotPrecheck false
noncomputable section
variable {n : ℕ} {xs : List ℚ} {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
    {K T : Finset (Label (n+1))} {rx : RationalData (edgeVec (n+1) xs)}
    {old : Prices (n+1)} {z : ℚ}
local notation "c₀" => divided old z
local notation "result₀" => constructForest (input old,xs)
local notation "s₀" => (result₀).1.2.2.2.2
local notation "data₀" => ((((input c₀,s₀),xs),n),(result₀).2.1)
variable {hs : ((constructForest (input old,xs)).1.2.2.2.2:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
local notation "𝔇" => ProjectionBound.band (realCost c₀) (edgeVec (n+1) xs) s₀ hs
local notation "𝕃" => provided (𝔇) (Near.feasible_gap hx)
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) (Near.feasible_gap hx)
variable {W : Realized (provided (ProjectionBound.band (realCost (divided old z)) (edgeVec (n+1) xs) (constructForest (input old,xs)).1.2.2.2.2 hs) (Near.feasible_gap hx)) T} {hc : Metric (divided old z)} {ht : IsKruskal (-(realCost (divided old z))) K}
    (A : Paid (hx:=hx) hc W rx ht (wirePlan ((((input (divided old z),(constructForest (input old,xs)).1.2.2.2.2),xs),n),(constructForest (input old,xs)).2.1)))
local notation "𝕘" => metric_gap hc
open Review.Initial.Access Discount.Cutoff Spokes Manuscript.Sparse.Shore

/-- The common budget leads to a strict improvement if no tested branch
is already below the target. The tree printed in the path phase also
determines the matrix comparison, connector prices and signed purchases. -/
theorem Paid.contradiction
    (v : Built (𝔇) hx (result₀).2)
    (hn : 3 ≤ n+1) (norm : (result₀).1.2.2.1 = input c₀)
    (replay : Execution.mk (𝕃) T W = Execution.mk v.P v.T v.Q)
    (unit : TSPGap.lpCost (realCost c₀) (edgeVec (n+1) xs) = 1)
    (hT : Bands.Greedy (𝕃).priorityKey T) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hpos : ∀ i, 0 < ((𝕃).trial i).x)
    (hscore : let g := metricData hn 𝕘 (Near.feasible_gap hx) unit ht
      totalScore W 𝕘 (g.H (𝔇).u) ≤ 3/2 + g.D (𝔇).u - uniform)
    (shift : let g := metricData hn 𝕘 (Near.feasible_gap hx) unit ht
      0 ≤ shiftRoom (g.H (𝔇).u) (g.D (𝔇).u) (g.residual (𝔇).u))
    (plain : Reservations.Exterior.PanelChart.Endpoints)
    (mixed : Reservations.Exterior.MixedChart.Endpoints)
    (branch : Spread.Floor Spread.singleBranch old xs z)
    (connectors : ∀ pay, Manuscript.Sparse.Prices W pay →
      uniform ≤ markerCost W pay ∧ uniform ≤ bridgeCost W pay ∧ uniform ≤ spineCost W pay)
    (mate : let g := metricData hn 𝕘 (Near.feasible_gap hx) unit ht
      ∀ pay, Manuscript.Sparse.Prices W pay →
      uniform ≤ mateTest W 𝕘 rx pay (g.H (𝔇).u) (g.D (𝔇).u))
    (meas : A.Measured) (buy : A.Purchases (by omega)) : False := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨find,detect,T₁,i,j,chosen,high⟩ :=
    Spread.singleBranch_bound hn' hc norm rfl v replay unit branch
  obtain ⟨Q,rows,joined,ν,hν,measured⟩ := meas
  have paid := actual_prices rx 𝕘 (Near.feasible_gap hx) A.C A.H A.E W hT A.distant full
    A.medium A.pool A.low A.high A.count A.witness A.second A.extra A.found hpos A.net
  obtain ⟨near,cross,deep⟩ := connectors _ paid
  have h : uniform < uniform * (1:ℝ) :=
    Manuscript.physical_table_cost 𝕘 (Near.feasible_gap hx) A.C ht W rx A.H A.E A.far
      A.extra A.found hn' unit one_pos hT A.distant full A.medium A.pool A.low A.high
      A.count A.witness A.second hpos A.net hscore (mate _ paid) near cross deep shift
      plain mixed joined ν hν measured detect chosen high A.mid A.disjoint A.edges
      A.valid A.charged A.cap A.sep buy
  exact (lt_irrefl uniform) (by simpa only [mul_one] using h)

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.Paid.contradiction
