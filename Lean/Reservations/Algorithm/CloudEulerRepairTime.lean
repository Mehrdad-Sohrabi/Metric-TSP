import CloudEulerEncoding
import MetricTSP.Algorithm.EulerPolyTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Paper.Cable
open Turing Turing.MultiTapeTM Flex

theorem shortcut_poly :
    ComputableInPolyTime (fun q : ℕ × Rows => MetricTSP.eulerShortcut q.1 q.2)
      (encPair encUnary linksCode) nodeCode :=
  convert_euler_time MetricTSP.eulerShortcut_polyTime

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.shortcut_poly
