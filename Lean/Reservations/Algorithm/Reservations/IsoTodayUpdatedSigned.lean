import Reservations.IsoTodayUpdatedDiagram
import Reservations.PanelSchedule
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 5500000

def RevisedConstruction : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (hc : IsMetric c) (C : ChildTrees (ProjectionBound.band c x s hs))
    {K : Finset (Label (n+1))} (ht : IsKruskal (-c) K) (hn : 2 ≤ n+1)
    (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (assignedDiagram hc C ht hn z).RevisedChecks c


theorem signed_of_revised (h : RevisedConstruction) : SignedConstruction := by
  intro n c x s hs hc C K ht hn z hz
  exact Purchase.Offer.Diagram.projAt_of_revised _
    (diagramWith_nested (Nat.succ_pos n) (Fin.last n) _ _ hn ht hc) (h hc C ht hn z hz)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.signed_of_revised
