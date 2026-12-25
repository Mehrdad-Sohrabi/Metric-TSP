import CloudCoverFairProgram
import CloudCoverFairSampleTime
import CloudCoverJoinTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for the row coefficients of the signed comparison. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2400000
set_option maxRecDepth 9800

abbrev rowEnc := encPair encNat (encPair nodeCode encRat)
abbrev ownEnc := encPair (encPair encNat encRat) (encPair rowEnc rowEnc)
abbrev arcEnc := encPair (encPair encNat pairEnc) rowEnc
abbrev bookEnc := encPair (encPair encUnary encUnary)
  (encPair (encPair (encList rowEnc) (encList ownEnc)) (encList arcEnc))
abbrev viewEnc := encPair encUnary nodeCode
abbrev runEnc := encPair bookEnc nodeCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair eval

theorem forms_poly : ComputableInPolyTime forms bookEnc nodesCode := by
  have p := (id' (encIn := bookEnc)).snd'.fst'
  have a := (ComputableInPolyTime.map (snd encNat (encPair nodeCode encRat)).fst').comp p.fst'
  have coin := (fst (encPair encNat encRat) (encPair rowEnc rowEnc)).fst'
  have b := (ComputableInPolyTime.map ((cons encNat).comp (coin.prod (const [])))).comp p.snd'
  exact (listAppend nodeCode).comp (a.prod b)

theorem markedOn_poly :
    ComputableInPolyTime (fun p : (ℕ × Bits) × Owner => markedOn p.1.1 p.1.2 p.2)
      (encPair viewEnc ownEnc) encBool :=
  let v := fst viewEnc ownEnc
  let t := (snd viewEnc ownEnc).snd'
  bool_xor.comp ((eval_poly.comp (v.prod t.fst'.snd'.fst')).prod
    (eval_poly.comp (v.prod t.snd'.snd'.fst')))

theorem designated_poly (b : Bool) :
    ComputableInPolyTime (fun p : Bits × Owner => designated b p.1 p.2)
      (encPair nodeCode ownEnc) encNat := by
  have a := snd nodeCode ownEnc
  exact ComputableInPolyTime.ite (beq (contains (fst nodeCode ownEnc) a.fst'.fst') (const b))
    a.snd'.fst'.fst' a.snd'.snd'.fst'

attribute [local irreducible] markedOn designated

theorem addition_poly (b : Bool) :
    ComputableInPolyTime (fun p : ((ℕ × Bits) × Row) × Owner =>
      addition b p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair viewEnc rowEnc) ownEnc) encRat := by
  have p := fst (encPair viewEnc rowEnc) ownEnc
  have a := snd (encPair viewEnc rowEnc) ownEnc
  have i := (designated_poly b).comp (p.fst'.snd'.prod a)
  have m := markedOn_poly.comp (p.fst'.prod a)
  exact ComputableInPolyTime.ite (beq i p.snd'.fst')
    (ComputableInPolyTime.ite m (const 0) a.fst'.snd') (const 0)

attribute [local irreducible] addition

theorem amount_poly :
    ComputableInPolyTime (fun p : (Book × Bits) × Row => amount p.1.1 p.1.2 p.2)
      (encPair runEnc rowEnc) encRat := by
  have q := fst runEnc rowEnc
  have r := snd runEnc rowEnc
  have v := q.fst'.fst'.fst'.prod q.snd'
  have b := ComputableInPolyTime.ite (eval_poly.comp (v.prod r.snd'.fst')) (const 0) r.snd'.snd'
  have f := fun x => rationalSum_poly.comp
    (mapWith (addition_poly x) (v.prod r) q.fst'.snd'.fst'.snd')
  exact rat_sub' (rat_add' b (f true)) (f false)

attribute [local irreducible] amount

theorem items_poly :
    ComputableInPolyTime (fun p : Book × Bits => items p.1 p.2) runEnc itemsEnc := by
  have e := snd runEnc arcEnc
  have w := amount_poly.comp ((fst runEnc arcEnc).prod e.snd')
  exact mapWith (e.fst'.fst'.prod (e.fst'.snd'.prod w)) id' (fst bookEnc nodeCode).snd'.snd'

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.items_poly
