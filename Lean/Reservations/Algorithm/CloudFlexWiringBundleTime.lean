import CloudFlexWiringBundle
import CloudFlexWiringCapacityTime
import CloudFlexTicketTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary Turing bound for all attachment computations from site tickets -/
namespace Reservations.Paper.Attach
open Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 980000
set_option maxRecDepth 8600

abbrev ticketsCode := encPair (encList ticketCode) (encList backboneCode)

section
attribute [local irreducible] encRat encNat encUnary encPair encList attachAt alternatives

theorem coveredLinks_poly :
    ComputableInPolyTime (fun p : RateBook × List Ticket × List Backbone => coveredLinks p.1 p.2)
      (encPair rateBookCode ticketsCode) rowsOfSides := by
  have hb := fst rateBookCode ticketsCode
  have p := snd rateBookCode ticketsCode
  have a := (ComputableInPolyTime.map alternatives_poly).comp p.fst'
  exact attachAt_poly.comp (hb.prod (a.prod p.snd'))

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.coveredLinks_poly
