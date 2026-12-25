import CloudFlexYSide
import Reservations.CloudProvider
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The fixed endpoint preferences of the attachment program. -/
noncomputable section
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
open scoped Classical
set_option maxHeartbeats 550000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : d.Schedules hx)

theorem canonical_owner : FirstOwner L := by
  intro i hz s S V h
  rfl

theorem canonical_source : FirstSource L := by
  intro i h
  unfold sideSource TopSide
  split <;> simp [*]

end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.canonical_owner
#print axioms Reservations.Paper.Flex.Measure.canonical_source
