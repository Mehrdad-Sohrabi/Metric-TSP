import CloudJointColors
import CloudJointMachineTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary running time for two-color selection

A branch descent discards a row containing all keys it can copy into the
protected pair. The total encoded state length cannot increase. -/
namespace Reservations.Paper.Cable.Coloring
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 8400

abbrev rowCode := encPair encNat (encPair indexCode (encPair indexCode
  (encPair indexCode linksCode)))
abbrev rowsCode := encList rowCode
abbrev pairCode := encPair indexCode indexCode
abbrev stateCode := encPair rowsCode (encPair encBool pairCode)
abbrev sideCode := encPair rowCode pairCode
abbrev compareCode := encPair rowCode rowCode
abbrev specCode := encPair rowCode encBool
abbrev tickCode := encPair rowCode stateCode
abbrev taskCode := encPair rowsCode rowCode

section
attribute [local irreducible] encPair encList encNat encUnary

theorem shade_poly : ComputableInPolyTime (fun p : Row × Key => shade p.1 p.2)
    (encPair rowCode indexCode) encBool :=
  contains (fst rowCode indexCode).snd'.snd'.snd'.snd' (snd rowCode indexCode)

theorem side_poly : ComputableInPolyTime (fun p : Row × Key × Key => side p.1 p.2.1 p.2.2)
    sideCode encBool := by
  have i := fst rowCode pairCode
  have q := snd rowCode pairCode
  have same := decide_eq' q.fst' i.snd'.snd'.snd'.fst'
  exact (shade_poly.comp (i.prod (ite' same q.snd' q.fst'))).of_enc_eq fun p => by
    by_cases h : p.2.1 = p.1.2.2.2.1 <;> simp only [side,z,Function.comp_apply,decide_eq_true_eq,h,↓reduceIte]

theorem here_poly : ComputableInPolyTime (fun p : Row × Row => here p.1 p.2)
    compareCode encBool := by
  have j := snd rowCode rowCode
  exact side_poly.comp ((fst rowCode rowCode).prod (j.snd'.fst'.prod j.snd'.snd'.fst'))

theorem stay_poly : ComputableInPolyTime (fun p : Row × Key × Key => stay p.1 p.2.1 p.2.2)
    sideCode indexCode := by
  have i := fst rowCode pairCode
  have q := snd rowCode pairCode
  have z' := i.snd'.snd'.snd'.fst'
  have s := shade_poly.comp (i.prod q.snd')
  exact (ite' (decide_eq' q.fst' z') q.snd' (ite' (decide_eq' s side_poly) q.snd' z')).of_enc_eq fun p => by
    by_cases h : p.2.1 = p.1.2.2.2.1 <;> simp only [stay,z,Function.comp_apply,decide_eq_true_eq,h,↓reduceIte]

attribute [local irreducible] shade side here stay
theorem branch_poly :
    ComputableInPolyTime (fun p : (Row × Bool) × List Row => branch p.1.1 p.1.2 p.2)
      (encPair specCode rowsCode) rowsCode := by
  have a := fst specCode rowCode
  have test := (here_poly.comp (a.fst'.prod (snd specCode rowCode))).beq a.snd'
  exact filterWith test (fst specCode rowsCode) (snd specCode rowsCode)

attribute [local irreducible] branch
theorem advance_poly :
    ComputableInPolyTime (fun p : (Row × Row) × State =>
      advance p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair compareCode stateCode) stateCode := by
  have t := fst compareCode stateCode
  have i := t.snd'
  have s := snd compareCode stateCode
  have q := s.snd'.snd'
  have a := here_poly.comp (i.prod t.fst')
  have d := side_poly.comp (i.prod q)
  have next := branch_poly.comp ((i.prod a).prod s.fst')
  have first := q.fst'.prod (stay_poly.comp (i.prod q))
  have opposite := ite' d i.snd'.snd'.fst' i.snd'.fst'
  have second := opposite.prod i.snd'.snd'.snd'.fst'
  exact (ite' (decide_eq' a d)
    (next.prod (s.snd'.fst'.prod first)) (next.prod ((bool_not.comp s.snd'.fst').prod second))).of_enc_eq fun p => by
    simp only [advance,other,x,y,z,Function.comp_apply,decide_eq_true_eq]

attribute [local irreducible] advance
theorem step_poly :
    ComputableInPolyTime (fun p : Row × State => step p.1 p.2)
      tickCode stateCode := by
  have t := fst rowCode stateCode
  have s := snd rowCode stateCode
  have i := listHeadDWithInput s.fst' (const default)
  have tail' := (listTail rowCode).comp s.fst'
  have freeze := bool_or' ((listIsEmpty' rowCode).comp s.fst') (t.fst'.beq i.fst')
  exact ite' freeze s (advance_poly.comp ((t.prod i).prod (tail'.prod s.snd')))

end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.step_poly
