import CloudEarlier
import CloudSecondWordsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Timing for earlier slots and opposite rows. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP
set_option maxHeartbeats 650000
set_option maxRecDepth 9200

section
attribute [local irreducible] encPair encUnary encNat encList encRat encBool
    settled xorBits atLayer slotWord

theorem lowerEntry_poly :
    ComputableInPolyTime (fun p : (ℕ × Owner) × Owner => lowerEntry p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary ownEnc) ownEnc) encBool := by
  have q := fst (encPair encUnary ownEnc) ownEnc
  have t := q.snd'.prod ((snd (encPair encUnary ownEnc) ownEnc).prod (const true (encOut:=encBool)))
  exact anyWith (atLayer_poly false) (q.fst'.prod t) (binary_range.comp q.fst')

theorem oppositeMember_poly :
    ComputableInPolyTime (fun p : ((ℕ × Rows) × Bits) × Bits =>
      oppositeMember p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair seekEnc nodeCode) nodeCode) encBool := by
  have q := fst (encPair seekEnc nodeCode) nodeCode
  have d := snd (encPair seekEnc nodeCode) nodeCode
  exact contains q.fst'.snd' (xorBits_poly.comp ((q.fst'.fst'.prod q.snd').prod d))

attribute [local irreducible] lowerEntry oppositeMember

variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {j : α → Owner}
  {L : α → Rows} {b : α → Bool}

theorem earlier_time (hp : ComputableInPolyTime p src bookEnc)
    (hj : ComputableInPolyTime j src ownEnc) :
    ComputableInPolyTime (fun x => earlier (p x) (j x)) src nodesCode := by
  have slots := id' (encIn:=ownEnc)
  have U := (cons nodeCode).comp ((slotWord_time slots (const true)).prod
    ((cons nodeCode).comp ((slotWord_time slots (const false)).prod (const []))))
  have ys := filterWith lowerEntry_poly (hp.fst'.fst'.prod hj) hp.snd'.fst'.snd'
  exact flatMapWith (U.comp (snd encBool ownEnc)) (const false) ys

attribute [local irreducible] earlier

theorem opposites_time (hp : ComputableInPolyTime p src bookEnc)
    (hL : ComputableInPolyTime L src nodesCode) (hj : ComputableInPolyTime j src ownEnc)
    (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => opposites (p x) (L x) (j x) (b x)) src nodesCode :=
  filterWith oppositeMember_poly ((hp.fst'.fst'.prod hL).prod (slotWord_time hj (bool_not.comp hb)))
    (earlier_time hp hj)

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.opposites_time
