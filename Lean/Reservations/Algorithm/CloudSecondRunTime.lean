import CloudSecondPolicy
import CloudSecondDivisionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The pass is polynomial for every polynomial-time exception predicate.
Its output can grow by at most the list of designation identifiers in one round. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500

abbrev pinPassEnc := encPair seenEnc encUnary
abbrev policyEnc {α : Type} (src : α ↪ List Bool) :=
  encPair (encPair (encPair src nodeCode) ownEnc) encBool
abbrev pinStepEnc {α : Type} (src : α ↪ List Bool) :=
  encPair (encPair src nodeCode) encNat

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair hit settled xorBits
    eval leading designated markedOn lanes divides

theorem markWord_poly :
    ComputableInPolyTime (fun t : ℕ × Owner => markWord t.1 t.2)
      (encPair encUnary ownEnc) nodeCode := by
  have s := (snd encUnary ownEnc).snd'
  exact xorBits_poly.comp (((fst encUnary ownEnc).prod s.fst'.snd'.fst').prod s.snd'.snd'.fst')

theorem matching_poly :
    ComputableInPolyTime (fun t : ((ℕ × Rows) × Bits) × Row =>
      matching t.1.1.1 t.1.1.2 t.1.2 t.2) (encPair residueEnc rowEnc) encBool := by
  have s := fst residueEnc rowEnc
  have a := (snd residueEnc rowEnc).snd'.fst'
  exact divides_poly.comp (s.fst'.prod (xorBits_poly.comp ((s.fst'.fst'.prod s.snd').prod a)))

attribute [local irreducible] matching markWord

theorem clearPolicy_poly :
    ComputableInPolyTime (fun t : ((Book × Bits) × Owner) × Bool =>
      clearPolicy t.1.1.1 t.1.1.2 t.1.2 t.2) (policyEnc bookEnc) encBool := by
  have t := fst (encPair runEnc ownEnc) encBool
  have n := t.fst'.fst'.fst'.fst'
  have q := markWord_poly.comp (n.prod t.snd')
  have l := lanes_poly.comp t.fst'
  exact bool_not.comp (anyWith matching_poly ((n.prod l).prod q) t.fst'.fst'.snd'.fst'.fst')

variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {v d : α → Bits}
    {f : α → Policy} {k : α → ℕ}
    (hp : ComputableInPolyTime p src bookEnc) (hv : ComputableInPolyTime v src nodeCode)
    (hd : ComputableInPolyTime d src nodeCode)
    (hf : ComputableInPolyTime (fun t : ((α × Bits) × Owner) × Bool =>
      f t.1.1.1 (p t.1.1.1) t.1.1.2 t.1.2 t.2) (policyEnc src) encBool)

include hp hv hd hf

theorem qualifies_time :
    ComputableInPolyTime (fun t : ((α × Bits) × ℕ) × Owner =>
      qualifies (f t.1.1.1) ((p t.1.1.1,v t.1.1.1),d t.1.1.1) t.1.1.2 t.1.2 t.2)
      (encPair (pinStepEnc src) ownEnc) encBool := by
  have t := fst (pinStepEnc src) ownEnc
  have a := snd (pinStepEnc src) ownEnc
  have b := hp.comp t.fst'.fst'
  have n := b.fst'.fst'
  have h₁ := leading_poly.comp (t.snd'.prod a.snd'.fst'.snd'.fst')
  have h₂ := markedOn_poly.comp ((n.prod (hv.comp t.fst'.fst')).prod a)
  have l := lanes_poly.comp (b.prod t.fst'.snd')
  have q := markWord_poly.comp (n.prod a)
  have h₃ := divides_poly.comp ((n.prod l).prod q)
  have c := contains (hd.comp t.fst'.fst') a.fst'.fst'
  have h₄ := hf.comp ((t.fst'.prod a).prod c)
  exact bool_and' (bool_and' (bool_and' h₁ (bool_not.comp h₂)) (bool_not.comp h₃)) h₄

attribute [local irreducible] qualifies

theorem addPins_time :
    ComputableInPolyTime (fun t : (α × Bits) × ℕ =>
      addPins (f t.1.1) ((p t.1.1,v t.1.1),d t.1.1) t.1.2 t.2) (pinStepEnc src) nodeCode := by
  have t := fst (encPair src nodeCode) encNat
  have q := filterWith (qualifies_time hp hv hd hf) id' (hp.comp t.fst').snd'.fst'.snd'
  have cells := mapWith (designated_poly true) (hd.comp t.fst') q
  exact (listAppend encNat).comp (t.snd'.prod cells)

theorem policyRun_time (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => policyRun (f x) (p x) (v x) (d x) (k x)) src nodeCode := by
  have bound := mapWith (designated_poly true) hd hp.snd'.fst'.snd'
  refine foldlWith_of_bounded_growth
    (step:=fun x => addPins (f x) ((p x,v x),d x)) id' (binary_range.comp hk)
    (const []) (addPins_time hp hv hd hf) bound.polyBounded_length ?_
  intro x P i _
  simp only [addPins,nodeCode,encList_append,List.length_append]
  apply Nat.add_le_add_left
  exact length_encList_sublist encNat (List.filter_sublist.map _)

omit hp hv hd hf in
theorem clearRun_poly : ComputableInPolyTime (fun t : Trial × ℕ =>
      clearRun t.1.1.1 t.1.1.2 t.1.2 t.2) pinPassEnc nodeCode := by
  have t := fst seenEnc encUnary
  have x := fst (encPair (encPair pinPassEnc nodeCode) ownEnc) encBool
  have test := clearPolicy_poly.comp
    (((x.fst'.fst'.fst'.fst'.fst'.prod x.fst'.snd').prod x.snd').prod
      (snd (encPair (encPair pinPassEnc nodeCode) ownEnc) encBool))
  exact policyRun_time (f:=fun _ => clearPolicy) t.fst'.fst' t.fst'.snd' t.snd' test
    (snd seenEnc encUnary)

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.clearRun_poly
