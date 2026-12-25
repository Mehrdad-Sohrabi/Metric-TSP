import Reservations.SiteSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Setting the terminal test to false preserves every outbound credit.
This auxiliary argument is used only for pricing, never for choosing
a physical contact. -/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection)

def openDirection := fun i U => 1 - H.outgoing i U

theorem direction_open : H.stopAt (openDirection H) = fun _ => False := by
  ext U
  simp only [stopAt,openDirection,iff_false]
  rintro ⟨i,_,h⟩
  linarith

end Reservations.Assembly.SiteRequests.Selection
#print axioms Reservations.Assembly.SiteRequests.Selection.direction_open
