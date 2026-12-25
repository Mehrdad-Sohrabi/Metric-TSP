import CloudJointMateExact
import CloudJointMatePulseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time of the mate branch on the shared physical input. -/
namespace Reservations.Paper.Cable.Mate
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

attribute [local irreducible] encPair encList encNat encRat encBool encUnary

theorem branch_poly : ComputableInPolyTime branch offerCode (encList natEncoding) :=
  Post.candidates_poly Due.pulse_poly Due.pulse_size Due.bank_poly

end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.branch_spec
#print axioms Reservations.Paper.Cable.Mate.branch_poly
