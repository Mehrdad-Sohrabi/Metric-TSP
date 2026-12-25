import CloudJointSheetsRun
import CloudJointPreparedTour
import CloudJointMarkerOutput
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Three connector tours from shared site records

The selection list is read by membership. The marker list contains one
ordered pair of endpoints per original index, with an arbitrary default
at indices that have no marker. The two other procedures receive just
the original tree, the scheduled sheets, the selected indices and the
rational edge vectors. -/
namespace Reservations.Paper.Cable.OldRows
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1450000
set_option maxRecDepth 11000

abbrev Job := MatrixInput × Layout
abbrev MarkerJob := MatrixInput × Layout × Rows
abbrev jobCode := encPair matrixEncoding layoutCode
abbrev markerCode := encPair matrixEncoding dataCode

def bridgeTour (x : Job) :=
  Pins.bridge (x.1,Pins.install Pins.moveRight (placeRows 0.07204 x.2))
def spineTour (x : Job) :=
  Pins.spine (x.1,Pins.install Pins.preferRight (placeRows 0.025 x.2))
def markerTour (x : MarkerJob) := MarkerBuild.tour (x.1,buildMarker x.2)

section
attribute [local irreducible] encPair encList encRat encUnary encNat placeRows Pins.install
attribute [local irreducible] Pins.spine Pins.bridge MarkerBuild.tour buildMarker

theorem bridgeTour_poly : ComputableInPolyTime bridgeTour jobCode natEncoding := by
  have rows := (placeRows_poly 0.07204).comp (snd matrixEncoding layoutCode)
  have flags := (Pins.install_poly Pins.moveRight_poly).comp rows
  exact Pins.bridge_poly.comp ((fst matrixEncoding layoutCode).prod flags)

theorem spineTour_poly : ComputableInPolyTime spineTour jobCode natEncoding := by
  have rows := (placeRows_poly 0.025).comp (snd matrixEncoding layoutCode)
  have flags := (Pins.install_poly Pins.preferRight_poly).comp rows
  exact Pins.spine_poly.comp ((fst matrixEncoding layoutCode).prod flags)

theorem markerTour_poly : ComputableInPolyTime markerTour markerCode natEncoding :=
  MarkerBuild.tour_poly.comp ((fst matrixEncoding dataCode).prod
    (buildMarker_poly.comp (snd matrixEncoding dataCode)))
end
end Reservations.Paper.Cable.OldRows

noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle Paper.Cable
open Paper.Cable.OldRows
set_option maxHeartbeats 1550000
set_option maxRecDepth 11400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ} {code : ℤ ↪ ℕ}
  (H : Quoted W pay S) (M : MarkerInput W pay)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
  {q : Reservations.Prices (n+1)} (hc : IsMetric c) (hn : 2 ≤ n)
  (unit : lpCost c x = 1) (hq : Reservations.Metric q) (eq : realCost q = c)
  {b : OldRows.Layout} {labels : Rows}

include full hT hc hn unit hq eq

include H in
theorem Quoted.bridge_from_records (miss : ∀ i ∈ S, ¬Stayed L i)
    (ok : Recorded W code S b) :
    ∃ ht : MetricTSP.IsTour (n+1) (bridgeTour (input q,b)),
      cycleCost q ht ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  obtain ⟨p,data,_⟩ := ok.ready (B:=H.batch) hT 0.07204
  have h := data.bridge_flags
  rw [show ((0.07204:ℚ):ℝ) = 0.07204 by norm_num] at h
  exact H.bridge_prepared full hT hc hn unit hq eq miss h

include H in
theorem Quoted.spine_from_records (cuts : PathCuts L T S)
    (stay : ∀ i ∈ S, Stayed L i) (ok : Recorded W code S b) :
    ∃ ht : MetricTSP.IsTour (n+1) (spineTour (input q,b)),
      cycleCost q ht ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  obtain ⟨p,data,tree⟩ := ok.ready (B:=H.batch) hT 0.025
  have h := data.spine_flags hT
  rw [show ((0.025:ℚ):ℝ) = 0.025 by norm_num] at h
  exact H.spine_prepared full hT hc hn unit hq eq cuts (Pins.rightSet L)
    (fun i hi => Pins.right_primary (full _) (H.far i hi) (H.regular i hi)) stay h tree

theorem MarkerInput.from_records (P : Reservations.Manuscript.Sparse.Prices W pay)
    (ok : Recorded W code M.A b) (edges : Displacements M.pick.selection labels) :
    ∃ ht : MetricTSP.IsTour (n+1) (markerTour (input q,b,labels)),
      cycleCost q ht ≤ markerCost W pay := by
  obtain ⟨p,old,r,rows⟩ := ok.marked edges
  exact M.prepared hT full hc hn unit hq eq P rows
end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Paper.Cable.OldRows.bridgeTour_poly
#print axioms Reservations.Paper.Cable.OldRows.spineTour_poly
#print axioms Reservations.Paper.Cable.OldRows.markerTour_poly
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.bridge_from_records
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.spine_from_records
#print axioms Reservations.Manuscript.Sparse.Shore.MarkerInput.from_records
