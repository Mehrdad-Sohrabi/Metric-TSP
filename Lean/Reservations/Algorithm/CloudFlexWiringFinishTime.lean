import CloudFlexWiringFinish
import CloudFlexWiringBundleTime
import CloudFlexDispatchTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary running time for the common attachment program -/
namespace Reservations.Paper.Attach
open Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1150000
set_option maxRecDepth 8800

abbrev realizeCode := encPair rateBookCode (encPair (encList siteEntryCode) (encList backboneCode))

section
attribute [local irreducible] encNat encRat encUnary encList encPair dispatch poolList coveredLinks

theorem realize_poly :
    ComputableInPolyTime (fun p : RateBook × List Measure.Entry × List Backbone => realize p.1 p.2)
      realizeCode (encPair rowsOfSides nodesCode) := by
  have p := id' (encIn:=realizeCode)
  have ts := dispatchAll_poly.comp p.snd'.fst'
  have links := coveredLinks_poly.comp (p.fst'.prod (ts.prod p.snd'.snd'))
  exact links.prod (poolList_poly.comp p.snd'.fst')

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.realize_poly
