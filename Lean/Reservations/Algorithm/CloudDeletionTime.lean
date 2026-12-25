import CloudDeletion
import CloudDeletionProjectTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Running time for the preference tests and descending deletion loop. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

abbrev requestEnc := encPair (encPair runEnc ownEnc) adviceRowEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
  slotWord firstCode settled markWord xorBits shiftSlot atLayer presentCode advicePairs
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {o : α → Owner}
    {a d : α → Bits} {k : α → ℕ} {z : α → AdviceRow} {b : α → Bool}

theorem reprCode_time (hp : ComputableInPolyTime p src bookEnc)
    (ho : ComputableInPolyTime o src ownEnc) (hz : ComputableInPolyTime z src adviceRowEnc)
    (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => reprCode (p x) (o x) (z x) (b x)) src encBool := by
  have u := slotWord_time hz.fst' hb
  have v := slotWord_time hz.snd'.fst' hz.snd'.snd'
  have n := hp.fst'.fst'
  exact beq (markWord_poly.comp (n.prod ho)) (xorBits_poly.comp ((n.prod u).prod v))

attribute [local irreducible] reprCode

theorem requestCode_poly :
    ComputableInPolyTime (fun x : ((Book × Bits) × Owner) × AdviceRow =>
      requestCode x.1.1.1 x.1.1.2 x.1.2 x.2) requestEnc encBool := by
  have x := id' (encIn:=requestEnc)
  have n := x.fst'.fst'.fst'.fst'.fst'
  have layer := anyWith (atLayer_poly false) (n.prod x.snd') (binary_range.comp n)
  have y := fst requestEnc encBool
  have b := snd requestEnc encBool
  have p := y.fst'.fst'.fst'
  have o := y.fst'.snd'
  have eq := reprCode_time p o y.snd' b
  have row := shiftSlot_time p.fst'.fst' (slotWord_time o (const false)) y.snd'.fst' (bool_not.comp b)
  have test := presentCode_time p y.fst'.fst'.snd' o row
  exact bool_and' layer (anyWith (bool_and' eq test) x (const [true,false]))

attribute [local irreducible] requestCode

theorem preferTrue_time (hp : ComputableInPolyTime p src bookEnc)
    (hd : ComputableInPolyTime d src nodeCode) (ho : ComputableInPolyTime o src ownEnc) :
    ComputableInPolyTime (fun x => preferTrue (p x) (d x) (o x)) src encBool :=
  anyWith requestCode_poly ((hp.prod hd).prod ho) (advicePairs_poly.comp hp)

attribute [local irreducible] preferTrue

theorem deletionStep_poly :
    ComputableInPolyTime (fun x : (Book × Bits) × ℕ => deletionStep x.1.1 x.1.2 x.2)
      projectEnc nodeCode := by
  have c := fst projectEnc ownEnc
  have o := snd projectEnc ownEnc
  have hl := leading_poly.comp (c.snd'.prod o.snd'.fst'.snd'.fst')
  have test := bool_and' hl (preferTrue_time c.fst'.fst' c.fst'.snd' o)
  have x := id' (encIn:=projectEnc)
  have hits := filterWith test x x.fst'.fst'.snd'.fst'.snd'
  have out := (ComputableInPolyTime.map (id' (encIn:=ownEnc)).fst'.fst').comp hits
  exact (listAppend encNat).comp (x.fst'.snd'.prod out)

theorem deletions_poly : ComputableInPolyTime deletions bookEnc nodeCode := by
  have x := id' (encIn:=bookEnc)
  have bound := (ComputableInPolyTime.map (id' (encIn:=ownEnc)).fst'.fst').comp x.snd'.fst'.snd'
  have xs := binary_range.comp x.fst'.fst'
  refine foldlWith_of_bounded_growth (step:=deletionStep) x ((listReverse encNat).comp xs)
    (const []) deletionStep_poly bound.polyBounded_length ?_
  intro p d k _
  simp only [deletionStep,nodeCode,encList_append,List.length_append]
  apply Nat.add_le_add_left
  exact length_encList_sublist encNat (List.filter_sublist.map _)

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.deletions_poly
