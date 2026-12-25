import CloudJointRoutineTime
import CloudJointResult
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit cost including the last reconstruction -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

abbrev answerCode := encPair historyCode linksCode
attribute [local irreducible] encPair encNat encUnary encList solve prepare replay

theorem result_poly {α : Type} {e : α ↪ List Bool}
    {count : α → ℕ} {build : α × History → Routine}
    (hc : ComputableInPolyTime count e encUnary)
    (hb : ComputableInPolyTime build (encPair e historyCode) routineCode) :
    ComputableInPolyTime (result count build) e answerCode := by
  have fixed := solve_poly hc hb
  have last := hb.comp ((ComputableInPolyTime.id' : ComputableInPolyTime
    (fun x : α => x) e e).prod fixed)
  have rows := (prepare_poly.comp (last.prod fixed)).fst'
  exact fixed.prod (replay_poly.comp rows)

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.result_poly
