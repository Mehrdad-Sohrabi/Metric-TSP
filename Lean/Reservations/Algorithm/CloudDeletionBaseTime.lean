import CloudDeletionBase
import CloudDeletionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Time bound for the base rows. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
  matchLead markWord projected deletions

theorem basePart_poly :
    ComputableInPolyTime (fun x : (Book × Bits) × Owner => basePart x.1.1 x.1.2 x.2)
      (encPair runEnc ownEnc) nodesCode := by
  have x := fst runEnc ownEnc
  have o := snd runEnc ownEnc
  have n := x.fst'.fst'.fst'
  have a := fst (encPair encUnary ownEnc) nodeCode
  have u := snd (encPair encUnary ownEnc) nodeCode
  have test := matchLead_poly.comp ((a.fst'.prod u).prod a.snd')
  have words := projected_time x.fst' x.snd' o
  have good := filterWith test (n.prod o) words
  exact (cons nodeCode).comp ((markWord_poly.comp (n.prod o)).prod good)

theorem base_poly : ComputableInPolyTime base bookEnc nodesCode := by
  have x := id' (encIn:=bookEnc)
  exact flatMapWith basePart_poly (x.prod deletions_poly) x.snd'.fst'.snd'

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.base_poly
