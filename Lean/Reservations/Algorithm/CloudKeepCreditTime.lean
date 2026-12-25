import CloudKeepCredit
import CloudFlexTotals
import CloudFlexPoleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A polynomial Turing bound for the pre-clearing volume comparisons -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1450000

abbrev marksCode := encPair nodesCode (encPair nodesCode nodesCode)
abbrev faceCode := encPair sidesCode encRat
abbrev volumesCode := encList faceCode
abbrev flagsCode := encPair (encPair encUnary encNat) marksCode
abbrev localFlagsCode := encPair flagsCode nodeCode
abbrev creditCode := encPair localFlagsCode volumesCode

section
attribute [local irreducible] encNat encUnary encList encPair encRat equalCity

theorem listedIn_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cell => listedIn p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary nodesCode) nodeCode) encBool := by
  have p := fst (encPair encUnary nodesCode) nodeCode
  have q := snd (encPair encUnary nodesCode) nodeCode
  have hit := filterWith equalCity_poly (p.fst'.prod q) p.snd'
  exact bool_not.comp ((listIsEmpty' nodeCode).comp hit)

attribute [local irreducible] listedIn

theorem usable_poly :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × Marks) × Cell =>
      usable p.1.1.1 p.1.1.2 p.1.2 p.2) localFlagsCode encBool := by
  have p := fst flagsCode nodeCode
  have q := snd flagsCode nodeCode
  have gone := listedIn_poly.comp ((p.fst'.fst'.prod p.snd'.fst').prod q)
  have can := listedIn_poly.comp ((p.fst'.fst'.prod p.snd'.snd'.fst').prod q)
  exact bool_not.comp (bool_and' gone (bool_or' (contains q p.fst'.snd') (bool_not.comp can)))

attribute [local irreducible] usable

theorem portion_poly :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × Marks) × Cell) × FaceValue =>
      portion p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair localFlagsCode faceCode) encRat := by
  have p := fst localFlagsCode faceCode
  have q := snd localFlagsCode faceCode
  have same := equalCity_poly.comp ((p.fst'.fst'.fst'.prod q.fst'.fst').prod p.snd')
  have ready := usable_poly.comp (p.fst'.prod q.fst'.snd')
  exact ComputableInPolyTime.ite (bool_and' same ready) q.snd' (const 0)

attribute [local irreducible] portion

theorem supplement_poly :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × Marks) × Cell) × Volumes =>
      supplement p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) creditCode encRat :=
  rationalSum_poly.comp
    (mapWith portion_poly (fst localFlagsCode volumesCode) (snd localFlagsCode volumesCode))

attribute [local irreducible] supplement

theorem gateAmount_poly :
    ComputableInPolyTime (fun p : (((ℕ × ℕ) × Marks) × Cell) × Volumes =>
      gateAmount p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) creditCode encRat := by
  have p := fst localFlagsCode volumesCode
  have n := p.fst'.fst'.fst'
  have marks := p.fst'.snd'
  have hr := listedIn_poly.comp ((n.prod marks.fst').prod p.snd')
  have ht := listedIn_poly.comp ((n.prod marks.snd'.snd').prod p.snd')
  have cap := ite_decide (rat_le' (const 2) supplement_poly) (const 2) supplement_poly
  exact (ComputableInPolyTime.ite (bool_and' hr ht) cap (const 0)).of_enc_eq fun p => by
    simp only [gateAmount,min_def,Function.comp_apply]

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.gateAmount_poly
