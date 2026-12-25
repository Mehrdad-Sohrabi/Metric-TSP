import CloudKeepOriginal
import CloudKeepCreditTime
import CloudKeepPortionTime
import CloudFlexOriginalTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for all original link portions and the two-sided support table -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem paidLinks_poly :
    ComputableInPolyTime (fun p : Vectors × List PaidRow => paidLinks p.1 p.2)
      (encPair fullCode (encList paidCode)) wholeLinksCode :=
  mapWith materialize_poly (fst fullCode (encList paidCode)) (snd fullCode (encList paidCode))

theorem amountsOf_poly : ComputableInPolyTime amountsOf wholeLinksCode volumesCode := by
  have v := snd encBool linkCode
  exact mapWith (v.fst'.prod (originalMass_poly.comp v)) (const true) oriented_poly

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.paidLinks_poly
#print axioms Reservations.Paper.Flex.amountsOf_poly
