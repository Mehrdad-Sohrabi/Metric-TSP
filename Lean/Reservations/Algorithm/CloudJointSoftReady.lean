import CloudBlockReady
import CloudJointSoftAnswer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A stable, standard supplier for all regional auctions -/
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Grid Grid.PriceFamily Cable Route Sections
set_option maxHeartbeats 2200000
set_option maxRecDepth 12100

def soft : Supplier := ScanPrice.Desk.answer

theorem soft_stable : Stable soft := by
  intro e es es' same b
  rw [soft,ScanPrice.Desk.answer,ScanPrice.Desk.answer,Sections.pivots_eq e b same]
  exact ScanPrice.Desk.serve_congr same _ _ _ _

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx}

theorem soft_ready (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (order : Ordered L) : Ready soft L := by
  intro P A _ _ ha _ R e h G es copy J hj b hb
  exact ScanPrice.Desk.answer_spec hc (full R) (ha R) h copy (order P A R G) hj hb

end
end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.soft_stable
#print axioms Reservations.Paper.Basis.Retail.soft_ready
