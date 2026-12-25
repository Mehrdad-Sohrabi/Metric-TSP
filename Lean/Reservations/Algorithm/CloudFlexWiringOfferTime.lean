import CloudFlexWiringOffer
import CloudFlexChoiceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Assigning all eligible contacts in polynomial time -/
namespace Reservations.Paper.Attach
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 660000

abbrev offerCode := encPair sidesCode (encPair encBool encRat)
abbrev demandCode := encPair encRat (encList offerCode)

section
attribute [local irreducible] encNat encRat encPair encBool encList

theorem leaders_poly :
    ComputableInPolyTime leaders (encList offerCode) (encList offerCode) := by
  have a := (fst (encPair (encList offerCode) offerCode) offerCode).snd'
  have b := snd (encPair (encList offerCode) offerCode) offerCode
  have t := rat_lt' a.snd'.snd' b.snd'.snd'
  have larger := filterWith t id' (fst (encList offerCode) offerCode)
  exact filterWith ((listIsEmpty' offerCode).comp larger) id' id'

attribute [local irreducible] leaders

theorem assign_poly : ComputableInPolyTime assign demandCode sidesCode := by
  have a := snd encBool offerCode
  have l := snd encRat (encList offerCode)
  have eligible := filterWith a.snd'.fst' (const true) l
  exact (listHeadDWithInput (leaders_poly.comp eligible) (const (([],[]),false,0))).fst'

theorem assignAll_poly :
    ComputableInPolyTime assignAll (encList demandCode) (encList sidesCode) :=
  ComputableInPolyTime.map assign_poly
end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.assignAll_poly
