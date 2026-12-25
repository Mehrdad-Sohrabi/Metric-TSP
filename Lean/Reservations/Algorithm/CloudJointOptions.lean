import CloudJointSheetsTour
import CloudJointFreshTour
import CloudJointDyeReady
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Actual tours for all three comparison prices

Each spine class yields its own tour. The half-payment lemma identifies
one of them as a witness, so the algorithm can test both without
computing a sum of site deficits. -/
namespace Reservations.Paper.Cable
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1440000
set_option maxRecDepth 11400

def dyed (b : Bool) (x : OldRows.Job) :=
  OldRows.spineTour (x.1,Coloring.divide b x.2)

section
attribute [local irreducible] encList encPair encRat encNat encBits encUnary Coloring.divide
theorem dyed_poly (b : Bool) : ComputableInPolyTime (dyed b) OldRows.jobCode natEncoding :=
  OldRows.spineTour_poly.comp ((fst matrixEncoding OldRows.layoutCode).prod
    ((Coloring.divide_poly b).comp (snd matrixEncoding OldRows.layoutCode)))
end
end Reservations.Paper.Cable

noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle Paper.Cable
open Paper.Cable.OldRows
set_option maxHeartbeats 1350000
set_option maxRecDepth 11100
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {pay : Fin L.m → ℝ} {code : ℤ ↪ ℕ}
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
  {q : Reservations.Prices (n+1)} (hc : IsMetric c) (hn : 2 ≤ n)
  (unit : lpCost c x = 1) (hq : Reservations.Metric q) (eq : realCost q = c)
  (P : Reservations.Manuscript.Sparse.Prices W pay) {r : OldRows.Layout}

include full hT hc hn unit hq eq P

theorem bridge_from_regular
    (ok : Recorded W code ((regularSites L pay).filter (fun i => ¬Stayed L i)) r) :
    ∃ ht : MetricTSP.IsTour (n+1) (bridgeTour (input q,r)),
      cycleCost q ht ≤ bridgeCost W pay := by
  have H := (Coloring.regular_quote full P).sub
    (show (regularSites L pay).filter (fun i => ¬Stayed L i) ⊆ regularSites L pay
      from filter_subset _ _)
  exact H.bridge_from_records full hT hc hn unit hq eq (fun _ hi => (mem_filter.mp hi).2) ok

theorem spine_from_regular
    (ok : Recorded W code ((regularSites L pay).filter (Stayed L)) r) :
    ∃ b : Bool, ∃ ht : MetricTSP.IsTour (n+1) (dyed b (input q,r)),
      cycleCost q ht ≤ spineCost W pay := by
  obtain ⟨b,A,H,cut,stay,h,price⟩ := Coloring.spine_selection hc hT full P ok
  obtain ⟨ht,le⟩ := H.spine_from_records full hT hc hn unit hq eq cut stay h
  exact ⟨b,ht,le.trans price⟩

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Paper.Cable.dyed_poly
#print axioms Reservations.Manuscript.Sparse.Shore.bridge_from_regular
#print axioms Reservations.Manuscript.Sparse.Shore.spine_from_regular
