import CloudProjectionChoose
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Timing of the search through ordered pairs with replacement -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 13500

abbrev examEnc := encPair bookEnc ownEnc
abbrev duoEnc := encPair nodeCode nodeCode
abbrev examPairEnc := encPair examEnc duoEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
    markWord xorBits Affine.oracle earlier

variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {j : α → Owner}
    {d x : α → Bits} {U : α → Rows}

theorem leadsToMark_time (hp : ComputableInPolyTime p src bookEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hd : ComputableInPolyTime d src nodeCode) :
    ComputableInPolyTime (fun z => leadsToMark (p z) (j z) (d z)) src encBool := by
  have n := hp.fst'.fst'
  have v := xorBits_poly.comp ((n.prod (markWord_poly.comp (n.prod hj))).prod hd)
  have q := fst (encPair encUnary nodeCode) ownEnc
  have k := snd (encPair encUnary nodeCode) ownEnc
  exact anyWith (beq q.snd' (markWord_poly.comp (q.fst'.prod k))) (n.prod v) hp.snd'.fst'.snd'

theorem betweenRows_time (hp : ComputableInPolyTime p src bookEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hx : ComputableInPolyTime x src nodeCode)
    (hd : ComputableInPolyTime d src nodeCode) :
    ComputableInPolyTime (fun z => betweenRows (p z) (j z) (x z) (d z)) src encBool :=
  Affine.oracle_time hp.fst'.fst' hx hd (markWord_poly.comp (hp.fst'.fst'.prod hj)) (earlier_time hp hj)

attribute [local irreducible] betweenRows leadsToMark
theorem acceptsRow_poly :
    ComputableInPolyTime (fun t : ((Book × Owner) × Bits × Bits) × Bits =>
      acceptsRow t.1.1.1 t.1.1.2 t.1.2 t.2) (encPair examPairEnc nodeCode) encBool := by
  have q := fst examPairEnc nodeCode
  have d := snd examPairEnc nodeCode
  have h := bool_not.comp (leadsToMark_time q.fst'.fst' q.fst'.snd' d)
  have b := betweenRows_time q.fst'.fst' q.fst'.snd' q.snd'.fst' d
  have c := betweenRows_time q.fst'.fst' q.fst'.snd' q.snd'.snd' d
  exact bool_or' (bool_or' (beq d q.snd'.fst') (beq d q.snd'.snd')) (bool_and' h (bool_or' b c))

attribute [local irreducible] acceptsRow
theorem passedPairs_time (hp : ComputableInPolyTime p src bookEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hu : ComputableInPolyTime U src nodesCode) :
    ComputableInPolyTime (fun z => passedPairs (p z) (j z) (U z)) src (encList duoEnc) := by
  have q := fst (encPair examEnc nodesCode) duoEnc
  have a := snd (encPair examEnc nodesCode) duoEnc
  have test := allWith acceptsRow_poly (q.fst'.prod a) q.snd'
  have pairs := flatMapWith (mapWith (id' (encIn:=duoEnc))
    (snd nodesCode nodeCode) (fst nodesCode nodeCode)) hu hu
  exact filterWith test ((hp.prod hj).prod hu) pairs

attribute [local irreducible] passedPairs
theorem twoTests_time (hp : ComputableInPolyTime p src bookEnc)
    (hj : ComputableInPolyTime j src ownEnc) (hu : ComputableInPolyTime U src nodesCode) :
    ComputableInPolyTime (fun z => twoTests (p z) (j z) (U z)) src nodesCode := by
  have t := ComputableInPolyTime.map (twoRows_time (fst nodeCode nodeCode) (snd nodeCode nodeCode))
  exact listHeadDWithInput (t.comp (passedPairs_time hp hj hu)) (const [])

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.twoTests_time
