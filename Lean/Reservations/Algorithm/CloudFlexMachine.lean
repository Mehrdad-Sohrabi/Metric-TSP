import CloudFlexTime
import PaperWall
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Matching the input and output encodings for the executable wall step
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ShiftMachine

theorem tables_machine :
    Machine stepDataEnc testsEnc
      (fun p : ((ℕ × Cells) × Cell) × Data => tables p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  compile tables_poly

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.tables_machine
