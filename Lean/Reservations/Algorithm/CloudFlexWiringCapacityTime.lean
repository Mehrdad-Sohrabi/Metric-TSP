import CloudFlexWiringCapacity
import CloudFlexWiringMenuTime
import CloudFlexOriginalTime
import CloudKeepIdentifyTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time including the exact rational capacity evaluation -/
namespace Reservations.Paper.Attach
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000
set_option maxRecDepth 9200

abbrev rateBookCode := encPair fullCode (encList clusterCode)
abbrev choicesCode := encPair encRat rowsOfSides
abbrev formsCode := encPair (encList choicesCode) (encList backboneCode)

section
attribute [local irreducible] encNat encRat encList encPair encUnary

theorem priceCandidate_poly :
    ComputableInPolyTime (fun p : RateBook × Cell × Cell => priceCandidate p.1 p.2)
      (encPair rateBookCode sidesCode) offerCode := by
  have hb := fst rateBookCode sidesCode
  have he := snd rateBookCode sidesCode
  have hp := lookup_poly.comp ((hb.fst'.fst'.prod hb.snd').prod he)
  have hv := materialize_poly.comp (hb.fst'.prod hp)
  exact he.prod ((const true).prod (originalMass_poly.comp hv))

attribute [local irreducible] priceCandidate

theorem priceDemand_poly :
    ComputableInPolyTime (fun p : RateBook × Choices => priceDemand p.1 p.2)
      (encPair rateBookCode choicesCode) demandCode := by
  have hb := fst rateBookCode choicesCode
  have hs := snd rateBookCode choicesCode
  exact hs.fst'.prod (mapWith priceCandidate_poly hb hs.snd')

attribute [local irreducible] attach priceDemand

theorem attachAt_poly :
    ComputableInPolyTime (fun p : RateBook × List Choices × List Backbone => attachAt p.1 p.2)
      (encPair rateBookCode formsCode) rowsOfSides := by
  have hb := fst rateBookCode formsCode
  have h := snd rateBookCode formsCode
  exact attach_poly.comp (hb.fst'.fst'.prod ((mapWith priceDemand_poly hb h.fst').prod h.snd'))

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.attachAt_poly
