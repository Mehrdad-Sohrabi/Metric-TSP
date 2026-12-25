import CloudJointBands
import CloudJointProgramTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for the bandwise assembly -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 600000

attribute [local irreducible] encPair encNat encList

theorem collect_poly : ComputableInPolyTime collect (encList bandCode) linksCode :=
  (flatten indexCode).comp (ComputableInPolyTime.map omissions_poly)

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.collect_poly
