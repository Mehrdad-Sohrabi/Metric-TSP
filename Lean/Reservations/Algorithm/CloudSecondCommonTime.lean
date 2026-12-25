import CloudSecondCommon
import CloudSecondWitnessTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Complexity of the three common tests. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev testListEnc := encList nodesCode

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
    slotWord firstCode settled markWord xorBits advicePairs atLayer hasPair
    occurrence hasDouble matchLead
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {p : α → Book}
    {j i : α → Owner} {b : α → Bool} {u v : α → Rows}

theorem twoClauses_time (hu : ComputableInPolyTime u src nodesCode)
    (hv : ComputableInPolyTime v src nodesCode) :
    ComputableInPolyTime (fun x => [u x,v x]) src testListEnc :=
  (cons nodesCode).comp (hu.prod ((cons nodesCode).comp (hv.prod (const []))))

theorem topClauses_time (hn : ComputableInPolyTime n src encUnary)
    (hj : ComputableInPolyTime j src ownEnc) (hb : ComputableInPolyTime b src encBool)
    (hi : ComputableInPolyTime i src ownEnc) :
    ComputableInPolyTime (fun x => topClauses (n x) (j x) (b x) (i x)) src testListEnc := by
  have m := markWord_poly.comp (hn.prod hj)
  have z := fun d => xorBits_poly.comp ((hn.prod m).prod (slotWord_time hi (const d)))
  have a := twoRows_time (markWord_poly.comp (hn.prod hi)) (z true)
  have more := twoClauses_time (oneRow_time (z true)) (oneRow_time (z false))
  have out := (cons nodesCode).comp (a.prod (ComputableInPolyTime.ite hb more (const [])))
  exact ComputableInPolyTime.ite (matchLead_poly.comp ((hn.prod m).prod hi)) out (const [])

theorem singleClauses_time (hp : ComputableInPolyTime p src bookEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => singleClauses (p x) (j x) (b x)) src testListEnc := by
  have u := occurrence_time hp hj hb
  have a := oneRow_time (slotWord_time u.snd'.fst' hb)
  have c := oneRow_time (slotWord_time u.snd'.snd'.fst' u.snd'.snd'.snd')
  have test := bool_and' u.fst' (bool_not.comp (hasDouble_time hp hj))
  exact ComputableInPolyTime.ite test (twoClauses_time a c) (const [])

attribute [local irreducible] topClauses singleClauses

theorem commonClauses_poly :
    ComputableInPolyTime (fun x : Book × Owner => commonClauses x.1 x.2)
      indexOwnerEnc testListEnc := by
  have t := fst indexOwnerEnc ownEnc
  have a := topClauses_time t.fst'.fst'.fst' t.snd'
    (bool_not.comp (hasPair_time t.fst' t.snd')) (snd indexOwnerEnc ownEnc)
  have q := fst indexOwnerEnc encBool
  have b := singleClauses_time q.fst' q.snd' (snd indexOwnerEnc encBool)
  have c := flatMapWith a id' (fst bookEnc ownEnc).snd'.fst'.snd'
  have d := flatMapWith b id' (const [true,false])
  exact (listAppend nodesCode).comp (c.prod d)

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.commonClauses_poly
