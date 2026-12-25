import CloudFlexInput
import Reservations.ChainHeads
import Reservations.SiteHeadShadow
import Reservations.CloudProvider
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The supplied schedule agrees with the prioritized head rule. -/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 900000

theorem guided {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {r : Fin n}
    {hx : x ∈ subtourLP n} {hc : IsMetric c}
    {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {L : d.Schedules hx} (Z : Cells) (choice : L = Bands.Schedules.provided d hx) :
    Convention hn C (portionAt (T:=T) C (HeadSite.everyEdge d hx) hc hK) r (true,Z) L.removals := by
  have eq : L.removals = omittedChildren d := by
    rw [choice,omittedChildren,dite_eq_left hx]
  rw [eq]
  intro i A
  rfl

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.guided
