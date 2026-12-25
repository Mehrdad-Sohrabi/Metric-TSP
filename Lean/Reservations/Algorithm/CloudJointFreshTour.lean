import CloudJointMarkerOutput
import CloudFlexMarkRun
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The marker tour from the original near-site table -/
namespace Reservations.Paper.Cable.Fresh
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 900000
set_option maxRecDepth 9400

abbrev dataCode := encPair matrixEncoding OldRows.layoutCode
def tour (p : MatrixInput × OldRows.Layout) := MarkerBuild.tour (p.1,setup p.2)

section
attribute [local irreducible] encPair encList encNat encRat encUnary setup
theorem tour_poly : ComputableInPolyTime tour dataCode natEncoding :=
  MarkerBuild.tour_poly.comp ((fst matrixEncoding OldRows.layoutCode).prod
    (setup_poly.comp (snd matrixEncoding OldRows.layoutCode)))
end
end Reservations.Paper.Cable.Fresh

noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle Paper.Cable
open Paper.Cable.OldRows
set_option maxHeartbeats 1250000
set_option maxRecDepth 10200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {pay : Fin L.m → ℝ} {code : ℤ ↪ ℕ}
  {q : Reservations.Prices (n+1)} {b : OldRows.Layout}

theorem marker_from_near (full : ∀ R, (L.localPlan R).Full)
    (hT : Bands.Greedy L.priorityKey T) (hc : IsMetric c) (hn : 2 ≤ n)
    (unit : lpCost c x = 1) (hq : Reservations.Metric q) (eq : realCost q = c)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (ok : Recorded W code (nearSites L pay) b) :
    ∃ ht : MetricTSP.IsTour (n+1) (Fresh.tour (input q,b)),
      cycleCost q ht ≤ markerCost W pay := by
  obtain ⟨M,p,old,r,rows⟩ := Fresh.setup_spec hc hT full P ok
  exact M.prepared hT full hc hn unit hq eq P rows
end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Paper.Cable.Fresh.tour_poly
#print axioms Reservations.Manuscript.Sparse.Shore.marker_from_near
