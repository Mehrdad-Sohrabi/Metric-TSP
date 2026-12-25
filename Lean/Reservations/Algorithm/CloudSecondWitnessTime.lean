import CloudSecondWordsTime
import CloudSecondWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Timing of the four-slot tests and optional witness dispatch. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev pairWordsEnc := encPair probeEnc (encPair probeEnc encBool)
abbrev externalEnc := encPair nodesCode pairWordsEnc
abbrev optionalEnc := encPair externalEnc encBool

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
    slotWord firstCode settled markWord xorBits advicePairs atLayer requiredSlots
    occurrence hasDouble firstSide sameRows insideRows
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {j : α → Owner}
    {π : α → Reduction} {b ex : α → Bool} {a c : α → Bits}

theorem twoRows_time (ha : ComputableInPolyTime a src nodeCode)
    (hc : ComputableInPolyTime c src nodeCode) :
    ComputableInPolyTime (fun x => [a x,c x]) src nodesCode :=
  (cons nodeCode).comp (ha.prod ((cons nodeCode).comp (hc.prod (const []))))

theorem oneRow_time (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => [a x]) src nodesCode :=
  (cons nodeCode).comp (ha.prod (const []))

theorem splitWords_time (hp : ComputableInPolyTime p src bookEnc)
    (hj : ComputableInPolyTime j src ownEnc) :
    ComputableInPolyTime (fun x => splitWords (p x) (j x)) src pairWordsEnc := by
  have hd := firstSide_time hp hj
  have hn := bool_not.comp hd
  have u := (occurrence_time hp hj hd).snd'
  have v := (occurrence_time hp hj hn).snd'
  have left := (slotWord_time u.fst' hd).prod (slotWord_time u.snd'.fst' u.snd'.snd')
  have right := (slotWord_time v.fst' hn).prod (slotWord_time v.snd'.fst' v.snd'.snd')
  exact left.prod (right.prod (hasDouble_time hp u.fst'))

attribute [local irreducible] splitWords

theorem extras_poly :
    ComputableInPolyTime (fun t : Rows × PairWords => extras t.1 t.2) externalEnc nodesCode := by
  have s := fst nodesCode pairWordsEnc
  have a := snd nodesCode pairWordsEnc
  have u := a.fst'.fst'
  have b := a.fst'.snd'
  have v := a.snd'.fst'.fst'
  have c := a.snd'.fst'.snd'
  have gate := a.snd'.snd'
  have h₁ := sameRows_time s (twoRows_time u v)
  have h₂ := bool_and' (sameRows_time s (twoRows_time b c)) (bool_not.comp gate)
  have h₃ := bool_and' (sameRows_time s (twoRows_time u c)) gate
  have h₄ := bool_and' (sameRows_time s (twoRows_time v b)) gate
  exact ComputableInPolyTime.ite h₁ (const [])
    (ComputableInPolyTime.ite h₂ (oneRow_time u)
      (ComputableInPolyTime.ite h₃ (oneRow_time b)
        (ComputableInPolyTime.ite h₄ (oneRow_time c) (const []))))

attribute [local irreducible] extras

theorem chooseWords_poly :
    ComputableInPolyTime (fun t : (Rows × PairWords) × Bool => chooseWords t.1.1 t.1.2 t.2)
      optionalEnc nodesCode := by
  have t := fst externalEnc encBool
  have s := t.fst'
  have a := t.snd'
  have u := twoRows_time a.fst'.fst' a.fst'.snd'
  have v := twoRows_time a.snd'.fst'.fst' a.snd'.fst'.snd'
  have more := (listAppend nodeCode).comp ((extras_poly.comp t).prod s)
  exact ComputableInPolyTime.ite (insideRows_time s u) u
    (ComputableInPolyTime.ite (insideRows_time s v) v
      (ComputableInPolyTime.ite (snd externalEnc encBool) more s))

attribute [local irreducible] chooseWords

theorem witnessWords_time (hp : ComputableInPolyTime p src bookEnc)
    (hπ : ComputableInPolyTime π src reductionEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hb : ComputableInPolyTime b src encBool)
    (he : ComputableInPolyTime ex src encBool) :
    ComputableInPolyTime (fun x => witnessWords (p x) (π x) (j x) (b x) (ex x)) src nodesCode := by
  have s := requiredSlots_time hp hπ hj hb
  have g := splitWords_time hp hj
  exact ComputableInPolyTime.ite (hasDouble_time hp hj)
    (chooseWords_poly.comp ((s.prod g).prod he)) (const [])

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.witnessWords_time
