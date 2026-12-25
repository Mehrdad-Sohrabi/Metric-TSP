import CloudThirdCodeHint
import CloudThirdCodeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial search for the bias category and advice -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

abbrev adviceRowEnc := encPair ownEnc (encPair ownEnc encBool)
abbrev adviceCodeEnc := encPair encBool adviceRowEnc
abbrev adviceTestEnc := encPair (encPair encUnary ownEnc) adviceRowEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
  slotWord firstCode settled markWord xorBits
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {i : α → Owner}

theorem advicePairs_poly :
    ComputableInPolyTime advicePairs bookEnc (encList adviceRowEnc) := by
  have a := fst ownEnc ownEnc
  have b := snd ownEnc ownEnc
  have one := (cons adviceRowEnc).comp ((a.prod (b.prod (const false))).prod (const []))
  have two := (cons adviceRowEnc).comp ((a.prod (b.prod (const true))).prod one)
  have u := fst (encList ownEnc) ownEnc
  have v := snd (encList ownEnc) ownEnc
  have form := flatMapWith two v u
  have data := (id' (encIn:=bookEnc)).snd'.fst'.snd'
  exact flatMapWith form data data

theorem atLayer_poly (strict : Bool) :
    ComputableInPolyTime (fun t : (ℕ × AdviceRow) × ℕ =>
      atLayer strict t.1.1 t.1.2 t.2) (encPair (encPair encUnary adviceRowEnc) encNat) encBool := by
  have u := fst (encPair encUnary adviceRowEnc) encNat
  have z := u.snd'
  have k := snd (encPair encUnary adviceRowEnc) encNat
  have a := leading_poly.comp (k.prod z.snd'.fst'.snd'.fst'.snd'.fst')
  have b := settled_time (binary_add' k (const 1)) z.fst'.snd'.fst'.snd'.fst'
  have c := settled_time k (markWord_poly.comp (u.fst'.prod z.fst'))
  exact bool_and' (bool_and' a (bool_not.comp b))
    (bool_or' (const (!strict)) (bool_not.comp c))

attribute [local irreducible] advicePairs atLayer

theorem justified_poly (strict : Bool) :
    ComputableInPolyTime (fun t : (ℕ × Owner) × AdviceRow => justified strict t.1.1 t.1.2 t.2)
      adviceTestEnc encBool := by
  have t := id' (encIn:=adviceTestEnc)
  have s := fst adviceTestEnc encBool
  have d := snd adviceTestEnc encBool
  have u := slotWord_time s.snd'.fst' d
  have v := slotWord_time s.snd'.snd'.fst' s.snd'.snd'.snd'
  have eq := beq (markWord_poly.comp s.fst') (xorBits_poly.comp ((s.fst'.fst'.prod u).prod v))
  have layer := anyWith (atLayer_poly strict) (t.fst'.fst'.prod t.snd')
    (binary_range.comp t.fst'.fst')
  exact bool_and' layer (anyWith eq t (const [true,false]))

attribute [local irreducible] justified

theorem biasCode_time (hp : ComputableInPolyTime p src bookEnc)
    (hi : ComputableInPolyTime i src ownEnc) :
    ComputableInPolyTime (fun x => biasCode (p x) (i x)) src encRat := by
  have yes := anyWith (justified_poly false) (hp.fst'.fst'.prod hi) (advicePairs_poly.comp hp)
  exact ComputableInPolyTime.ite yes (const (291142/1000000)) (const (497792/1000000))

theorem hintCode_time (hp : ComputableInPolyTime p src bookEnc)
    (hi : ComputableInPolyTime i src ownEnc) :
    ComputableInPolyTime (fun x => hintCode (p x) (i x)) src adviceCodeEnc :=
  firstCode_time (filterWith (justified_poly true) (hp.fst'.fst'.prod hi) (advicePairs_poly.comp hp))
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.biasCode_time
#print axioms Reservations.Paper.Fair.Search.hintCode_time
