import CloudEulerRepair
import CloudFlexTreeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Paper.Cable
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex

theorem convert_euler_time
    (time : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => MetricTSP.eulerShortcut p.1 p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList encNat)) :
    ComputableInPolyTime (fun q : ℕ × Rows => MetricTSP.eulerShortcut q.1 q.2)
      (encPair encUnary linksCode) nodeCode := by
  exact time.comp ((unary_to_binary.comp (fst encUnary linksCode)).prod
    (snd encUnary linksCode))

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.convert_euler_time
