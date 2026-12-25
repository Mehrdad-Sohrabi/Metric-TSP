import CloudJointMarkSetup
import CloudJointMarkerBuildTime
import CloudJointMarkerTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The complete priced marker comparison before anchor decisions -/
namespace Reservations.Paper.Cable.MarkerBuild
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 830000
set_option maxRecDepth 10000

abbrev Data := MatrixInput × Setup
abbrev dataCode := encPair matrixEncoding setupCode
def tour (p : Data) := MarkerPass.tour (p.1,program p.2,menu p.2)

section
attribute [local irreducible] encPair encList encNat encRat encUnary menu program
theorem tour_poly : ComputableInPolyTime tour dataCode natEncoding := by
  have q := fst matrixEncoding setupCode
  have p := snd matrixEncoding setupCode
  exact MarkerPass.tour_poly.comp (q.prod ((program_poly.comp p).prod (menu_poly.comp p)))
end
end Reservations.Paper.Cable.MarkerBuild

noncomputable section
namespace Reservations.Manuscript.Sparse.Shore.MarkerInput
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Marker Paper.Cable
set_option maxHeartbeats 1450000
set_option maxRecDepth 10100
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ}
  (M : MarkerInput W pay) (hT : Bands.Greedy L.priorityKey T)
  (full : ∀ R, (L.localPlan R).Full)
  {q : Reservations.Prices (n+1)} {b : MarkerBuild.Setup}
  {code : ℤ ↪ ℕ} {p : Fin M.A.card → MarkerBuild.Event}
  {old : Fin L.m → MarkerBuild.Past} {r : Fin M.Aᶜ.card → MarkerBuild.Rest}

include full hT in
theorem prepared (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (hq : Reservations.Metric q) (eq : realCost q = c)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (ok : MarkerBuild.RowsAt M.pick.selection code b p old r) :
    ∃ ht : MetricTSP.IsTour (n+1) (MarkerBuild.tour (input q,b)),
      cycleCost q ht ≤ markerCost W pay :=
  M.tour hT full hc hn unit hq eq P (ok.ready full) (ok.tests full)
end Reservations.Manuscript.Sparse.Shore.MarkerInput
#print axioms Reservations.Paper.Cable.MarkerBuild.tour_poly
#print axioms Reservations.Manuscript.Sparse.Shore.MarkerInput.prepared
