import CloudJointSoftReady
import CloudJointSoftAnswerTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Runtime of the standard supplier on arbitrary machine inputs -/
namespace Reservations.Paper.Basis.Retail

theorem soft_time : Timed soft := ScanPrice.Desk.answer_time

end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.soft_time
