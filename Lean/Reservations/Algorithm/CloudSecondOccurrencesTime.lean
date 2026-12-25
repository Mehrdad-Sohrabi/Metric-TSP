import CloudSecondOccurrences
import CloudThirdCodeBiasTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Timing the two ordered occurrence searches. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev incidenceEnc := encPair (encPair encUnary ownEnc) encBool
abbrev indexOwnerEnc := encPair bookEnc ownEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
    slotWord firstCode settled markWord xorBits advicePairs atLayer

theorem occurs_poly : ComputableInPolyTime (fun u : ((ℕ × Owner) × Bool) × AdviceRow =>
    occurs u.1.1.1 u.1.1.2 u.1.2 u.2) (encPair incidenceEnc adviceRowEnc) encBool := by
  have t := fst incidenceEnc adviceRowEnc
  have a := snd incidenceEnc adviceRowEnc
  have n := t.fst'.fst'
  have layer := anyWith (atLayer_poly false) (n.prod a) (binary_range.comp n)
  have b := slotWord_time a.fst' t.snd'
  have c := slotWord_time a.snd'.fst' a.snd'.snd'
  have test := beq (markWord_poly.comp t.fst') (xorBits_poly.comp ((n.prod b).prod c))
  exact bool_and' layer test

attribute [local irreducible] occurs
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {j : α → Owner} {b : α → Bool}
    (hp : ComputableInPolyTime p src bookEnc) (hj : ComputableInPolyTime j src ownEnc)
include hp hj

theorem occurrence_time (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => occurrence (p x) (j x) (b x)) src adviceCodeEnc :=
  firstCode_time (filterWith occurs_poly ((hp.fst'.fst'.prod hj).prod hb)
    (advicePairs_poly.comp hp))

attribute [local irreducible] occurrence

theorem hasPair_time : ComputableInPolyTime (fun x => hasPair (p x) (j x)) src encBool :=
  bool_or' (occurrence_time hp hj (const true)).fst' (occurrence_time hp hj (const false)).fst'

theorem hasDouble_time : ComputableInPolyTime (fun x => hasDouble (p x) (j x)) src encBool :=
  bool_and' (occurrence_time hp hj (const true)).fst' (occurrence_time hp hj (const false)).fst'

theorem higherLeft_time : ComputableInPolyTime (fun x => higherLeft (p x) (j x)) src encBool := by
  have i := (occurrence_time hp hj (const true)).snd'.snd'.fst'
  have k := (occurrence_time hp hj (const false)).snd'.snd'.fst'
  have n := hp.fst'.fst'
  exact anyWith (atLayer_poly false) (n.prod (i.prod (k.prod (const true)))) (binary_range.comp n)

attribute [local irreducible] higherLeft hasDouble

theorem firstSide_time : ComputableInPolyTime (fun x => firstSide (p x) (j x)) src encBool :=
  beq (higherLeft_time hp hj) (hasDouble_time hp (occurrence_time hp hj (const true)).snd'.fst')

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.firstSide_time
