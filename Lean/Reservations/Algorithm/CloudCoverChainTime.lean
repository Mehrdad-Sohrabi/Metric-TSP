import CloudCoverChain
import CloudCoverZeroTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Runtime of the threshold head and direction tables. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1450000
set_option maxRecDepth 7900

abbrev feedEnc := encPair paidInputCode (encPair ratListEnc (encList pairEnc))

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  readHead endpoint paidEdges freeEdges

theorem paidChannels_time :
    ComputableInPolyTime
      (fun p : PaidInput => paidChannels p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      paidInputCode rowsOfSides :=
  mapWith (locateHead_poly.prod (snd geoCode routeCode).fst'.snd')
    (fst geoCode routesCode) (snd geoCode routesCode)

attribute [local irreducible] paidChannels

theorem feed_time :
    ComputableInPolyTime feed feedEnc (encPair rowsOfSides rowsOfSides) := by
  have h := fst paidInputCode (encPair ratListEnc (encList pairEnc))
  have x := snd paidInputCode (encPair ratListEnc (encList pairEnc))
  have n := unary_to_binary.comp h.fst'.fst'.fst'.fst'
  have f := freeEdges_time.comp ((n.prod x.fst').prod x.snd')
  exact ((listAppend sidesCode).comp ((paidEdges_poly.comp h).prod f)).prod
    ((listAppend sidesCode).comp ((paidChannels_time.comp h).prod f))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.feed_time
