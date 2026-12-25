import CloudFlexWiringPairs
import CloudFlexWiringStepsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bound for the unpriced paid-link list -/
namespace Reservations.Paper.Attach
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 790000

section
attribute [local irreducible] encUnary encNat encList encPair connect

theorem increasing_poly : ComputableInPolyTime increasing indexCode encBool :=
  binary_lt' (fst encNat encNat) (snd encNat encNat)

theorem records_poly :
    ComputableInPolyTime (fun p : Cells × Index => records p.1 p.2)
      (encPair nodesCode indexCode) sidesCode := by
  have hi := snd nodesCode indexCode
  have hl := fst nodesCode indexCode
  exact (listGetD_binary (encA:=nodeCode) [] hl hi.fst').prod
    (listGetD_binary (encA:=nodeCode) [] hl hi.snd')

theorem halfEdges_poly : ComputableInPolyTime halfEdges inputCode linksCode :=
  filterWith (increasing_poly.comp (snd encBool indexCode)) (const true) connect_poly

theorem pairs_poly : ComputableInPolyTime pairs inputCode (encList sidesCode) :=
  mapWith records_poly (fst treeCode (encPair linksCode entriesCode)).fst' halfEdges_poly

theorem assemble_poly : ComputableInPolyTime assemble (encList inputCode) (encList sidesCode) :=
  flatMapWith (pairs_poly.comp (snd encBool inputCode)) (const true) id'

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.assemble_poly
