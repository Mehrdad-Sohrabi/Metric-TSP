import CloudJointCommittedPrice
import CloudJointPaidRows
import CloudJointTimedSets
import CloudJointTableTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A marker tour from a static input

The machine receives the normalized rational matrix, a list of
connector and ordinary records, and the allowed tests for each
choice. It computes the parity vector, retained edges, and the
actual tests used by the priced-join algorithm. -/
namespace Reservations.Paper.Cable.MarkerPass
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 850000
set_option maxRecDepth 9300

abbrev Instance := MatrixInput × Program × ChoicesAt.Menu
abbrev dataCode := encPair programCode ChoicesAt.menuCode
abbrev instanceCode := encPair matrixEncoding dataCode

def tour (b : Instance) :=
  Reservations.Price.run (b.1,paying b.2.1,ChoicesAt.select b.2.2 (run b.2.1))

section
attribute [local irreducible] encPair encList encNat encRat encUnary
theorem tour_poly : ComputableInPolyTime tour instanceCode natEncoding := by
  have h := fst matrixEncoding dataCode
  have d := snd matrixEncoding dataCode
  have ans := run_poly.comp d.fst'
  have links := paying_poly.comp d.fst'
  have tests := ChoicesAt.select_poly.comp (d.snd'.prod ans)
  exact Reservations.Price.run_poly.comp (h.prod (links.prod tests))
end
end Reservations.Paper.Cable.MarkerPass

noncomputable section
namespace Reservations.Manuscript.Sparse.Shore.MarkerInput
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Marker Paper.Cable
set_option maxHeartbeats 1850000
set_option maxRecDepth 10200

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ}
  (M : MarkerInput W pay) (hT : Bands.Greedy L.priorityKey T)
  (full : ∀ R, (L.localPlan R).Full) {b : MarkerPass.Program}
  {q : Reservations.Prices (n+1)} {menu : ChoicesAt.Menu}

local notation "B" => M.pick.selection
local notation "F" => Lifted.Switch.reversals (B) full
local notation "cut" => And.right (And.right (M.pick.reversal_spec hT full M.fit))
local notation "V" => Orient.Timed.valid (B) full (F) (cut)
local notation "D" => Orient.layout (B) full (F)

include hT in
theorem tour (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (hq : Reservations.Metric q) (eq : realCost q = c)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (ok : MarkerPass.Inputs (D) b)
    (tests : ChoicesAt.Static (D) c menu) :
    ∃ ht : MetricTSP.IsTour (n+1) (MarkerPass.tour (input q,b,menu)),
      cycleCost q ht ≤ markerCost W pay := by
  refine M.marker_run hT full (es:=MarkerPass.paying b)
    (rows:=ChoicesAt.select menu (MarkerPass.run b)) hc hn unit hq eq P ok ?_
  refine ⟨MarkerPass.paying_spec (V) ok,?_⟩
  exact ChoicesAt.marker_tests (V) ok tests (Orient.Timed.static_sets (B) full (F) (cut))

end Reservations.Manuscript.Sparse.Shore.MarkerInput
#print axioms Reservations.Paper.Cable.MarkerPass.tour_poly
#print axioms Reservations.Manuscript.Sparse.Shore.MarkerInput.tour
