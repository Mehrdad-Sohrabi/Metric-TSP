import CloudFlexDispatch
import CloudFlexTicketTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Turing bounds for generating all request tickets -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1950000
set_option maxRecDepth 9300

abbrev ratesCode := encPair encRat encRat
abbrev feesCode := encPair (encPair ratesCode ratesCode) (encPair encRat (encPair encRat encBool))
abbrev siteEntryCode := encPair sourceTestCode feesCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem positiveTicket_poly :
    ComputableInPolyTime positiveTicket ticketCode (encList ticketCode) := by
  have p := id' (encIn:=ticketCode)
  exact ite_decide (rat_lt' (const 0) p.snd'.fst')
    ((ComputableInPolyTime.cons ticketCode).comp (p.prod (const []))) (const [])

attribute [local irreducible] positiveTicket

theorem dispatch_poly : ComputableInPolyTime dispatch siteEntryCode (encList ticketCode) := by
  have p := fst sourceTestCode feesCode
  have ends := p.fst'.snd'.fst'.fst'
  have z := snd sourceTestCode feesCode
  have u := z.fst'.fst'
  have v := z.fst'.snd'
  have a := positiveTicket_poly.comp (p.prod (u.fst'.prod ((const 0).prod ends.fst')))
  have b := positiveTicket_poly.comp (p.prod (v.fst'.prod ((const 0).prod ends.snd')))
  have c := positiveTicket_poly.comp (p.prod (z.snd'.fst'.prod ((const 1).prod (const []))))
  have d := positiveTicket_poly.comp (p.prod (z.snd'.snd'.fst'.prod ((const 2).prod (const []))))
  have e := positiveTicket_poly.comp (p.prod (u.snd'.prod ((const 3).prod ends.fst')))
  have f := positiveTicket_poly.comp (p.prod (v.snd'.prod ((const 3).prod ends.snd')))
  have last := (ComputableInPolyTime.cons ticketCode).comp
    ((p.prod ((const 0).prod ((const 4).prod (const [])))).prod (const []))
  have g := ComputableInPolyTime.ite z.snd'.snd'.snd' last (const [])
  have plus := listAppend ticketCode
  have ab := plus.comp (a.prod b)
  have abc := plus.comp (ab.prod c)
  have abcd := plus.comp (abc.prod d)
  have abcde := plus.comp (abcd.prod e)
  have abcdef := plus.comp (abcde.prod f)
  exact plus.comp (abcdef.prod g)

attribute [local irreducible] dispatch

theorem dispatchAll_poly : ComputableInPolyTime (fun D : List Entry => D.flatMap dispatch)
    (encList siteEntryCode) (encList ticketCode) :=
  flatMapWith (dispatch_poly.comp (snd encBool siteEntryCode)) (const true) id'

theorem poolList_poly : ComputableInPolyTime poolList (encList siteEntryCode) nodesCode := by
  have t := snd encBool ticketCode
  have chosen := filterWith (beq t.snd'.snd'.fst' (const 0)) (const true) dispatchAll_poly
  exact mapWith t.snd'.snd'.snd' (const true) chosen

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.dispatchAll_poly
#print axioms Reservations.Paper.Flex.Measure.poolList_poly
