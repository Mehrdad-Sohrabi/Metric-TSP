import CloudFlexSetup
import CloudFlexOrderTime
import CloudFlexOriginalTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Polynomial time for building the route data from the original links
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 500000

section
attribute [local irreducible] encUnary encNat encList encRat encPair
attribute [local irreducible] rawRoutes clearRoot byCity

theorem setup_poly : ComputableInPolyTime (fun p : RawInput =>
    setup p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) rawCode routesCode := by
  have hp := fst (encPair policyCode nodesCode) wholeLinksCode
  have hj := snd (encPair policyCode nodesCode) wholeLinksCode
  have hx := byCity_poly.comp (hp.fst'.fst'.fst'.prod hp.snd')
  have hc := clearRoots_poly.comp (hp.fst'.fst'.snd'.prod hj)
  exact rawRoutes_poly.comp ((hp.fst'.prod hx).prod hc)
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.setup_poly
