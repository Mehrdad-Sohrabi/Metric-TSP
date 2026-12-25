import CloudSecondWords
import CloudSecondSheetTime
import CloudSecondOccurrencesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Timing for the lists of forced witnesses and ordinary agreement tests. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
    slotWord firstCode settled markWord xorBits advicePairs atLayer

variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {j : α → Owner}
    {π : α → Reduction} {b : α → Bool} {s t : α → Rows}

theorem insideRows_time (hs : ComputableInPolyTime s src nodesCode)
    (ht : ComputableInPolyTime t src nodesCode) :
    ComputableInPolyTime (fun x => insideRows (s x) (t x)) src encBool :=
  allWith (contains (fst nodesCode nodeCode) (snd nodesCode nodeCode)) ht hs

theorem sameRows_time (hs : ComputableInPolyTime s src nodesCode)
    (ht : ComputableInPolyTime t src nodesCode) :
    ComputableInPolyTime (fun x => sameRows (s x) (t x)) src encBool :=
  bool_and' (insideRows_time hs ht) (insideRows_time ht hs)

theorem wordIsSlot_poly :
    ComputableInPolyTime (fun t : Book × Bits => wordIsSlot t.1 t.2) runEnc encBool := by
  have a := fst (encPair nodeCode ownEnc) encBool
  have b := snd (encPair nodeCode ownEnc) encBool
  have check := anyWith (beq a.fst' (slotWord_time a.snd' b)) id' (const [true,false])
  exact anyWith check (snd bookEnc nodeCode) (fst bookEnc nodeCode).snd'.fst'.snd'

variable (hp : ComputableInPolyTime p src bookEnc)
    (hπ : ComputableInPolyTime π src reductionEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hb : ComputableInPolyTime b src encBool)
include hπ hj hb

theorem reductions_time : ComputableInPolyTime (fun x => reductions (π x) (j x) (b x)) src nodesCode := by
  have test := beq (snd keyEnc (encPair keyEnc nodeCode)).fst' (fst keyEnc (encPair keyEnc nodeCode))
  have matched := filterWith test (hj.fst'.fst'.prod hb) hπ
  exact (ComputableInPolyTime.map (snd keyEnc nodeCode)).comp matched

attribute [local irreducible] reductions wordIsSlot
include hp

theorem agreements_time :
    ComputableInPolyTime (fun x => agreements (p x) (π x) (j x) (b x)) src nodesCode :=
  let n := hp.fst'.fst'
  mapWith xorBits_poly (n.prod (markWord_poly.comp (n.prod hj))) (reductions_time hπ hj hb)

attribute [local irreducible] agreements

theorem requiredSlots_time :
    ComputableInPolyTime (fun x => requiredSlots (p x) (π x) (j x) (b x)) src nodesCode :=
  filterWith wordIsSlot_poly hp (agreements_time hp hπ hj hb)

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.requiredSlots_time
