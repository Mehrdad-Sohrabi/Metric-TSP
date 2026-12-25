import CloudDirectionExact
import CloudSideMachine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for constructing an integer null direction. The data
contain only Boolean observations. Rational coordinates and the common
denominator use binary arithmetic throughout. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SmallCut
set_option maxHeartbeats 350000
set_option maxRecDepth 9500

namespace DirectionAffine
abbrev indexedEnc := encPair dirInputEnc encUnary

section
attribute [local irreducible] encUnary encNat encRat encIntBin encBool encList encPair

theorem entry_poly :
    ComputableInPolyTime (fun p : ((ℕ × Search.Tags) × ℕ) × ℕ =>
      entry p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair indexedEnc encUnary) encIntBin := by
  have t := fst indexedEnc encUnary
  have s := listGetDWithInput t.fst'.snd' (snd indexedEnc encUnary) []
  have e := bool_or' (decide_eq' t.snd' t.fst'.fst') (listGetDWithInput s t.snd' false)
  exact ComputableInPolyTime.ite e (const 1) (const 0)

attribute [local irreducible] entry

theorem signedRow_poly (a : ℤ) :
    ComputableInPolyTime (fun p : (ℕ × Search.Tags) × ℕ =>
      signedRow p.1.1 p.1.2 p.2 a) indexedEnc recordEnc := by
  have t := fst dirInputEnc encUnary
  have m := (length_list (encList encBool)).comp t.snd'
  exact (mapWith (intBin_mul' (const a) entry_poly) id' (range.comp m)).prod (const 0)

theorem equalities_poly :
    ComputableInPolyTime (fun p : ℕ × Search.Tags => equalities p.1 p.2) dirInputEnc rowsEnc := by
  have k := unary_add' (fst encUnary Search.tagsEnc) (const 1)
  have rows := (cons recordEnc).comp ((signedRow_poly 1).prod
    ((cons recordEnc).comp ((signedRow_poly (-1)).prod (const []))))
  exact flatMapWith rows id' (range.comp k)

theorem job_poly :
    ComputableInPolyTime (fun p : (ℕ × Search.Tags) × ℕ =>
      job p.1.1 p.1.2 p.2) indexedEnc jobEnc := by
  have a := fst dirInputEnc encUnary
  have m := (length_list (encList encBool)).comp a.snd'
  have r := range.comp m
  have i := unary_to_binary.comp (snd dirInputEnc encUnary)
  have one := point_poly (fst encNat encUnary) (snd encNat encUnary)
  have up := (mapWith one i r).prod (const (1:ℤ) (encOut:=encIntBin))
  have cost := mapWith (intBin_mul' (const (-1)) one) i r
  have rows := (cons recordEnc).comp (up.prod (equalities_poly.comp a))
  exact (m.prod rows).prod cost

attribute [local irreducible] job solve

theorem attempt_poly :
    ComputableInPolyTime (fun p : (ℕ × Search.Tags) × ℕ =>
      attempt p.1.1 p.1.2 p.2) indexedEnc (encList ratListEnc) := by
  have xs := solve_poly.comp job_poly
  have z := listGetDWithInput xs (snd dirInputEnc encUnary) 0
  exact ComputableInPolyTime.ite (rat_lt' (const 0) z)
    ((cons ratListEnc).comp (xs.prod (const []))) (const [])

attribute [local irreducible] attempt

theorem choose_poly :
    ComputableInPolyTime (fun p : ℕ × Search.Tags => choose p.1 p.2) dirInputEnc ratListEnc := by
  have m := (length_list (encList encBool)).comp (snd encUnary Search.tagsEnc)
  exact listHeadDWithInput (flatMapWith attempt_poly id' (range.comp m)) (const [])

theorem splitInt_poly : ComputableInPolyTime splitInt encIntBin pairEnc :=
  intBin_toNat.prod (intBin_toNat.comp (intBin_mul' (const (-1)) id'))

theorem clearTo_poly :
    ComputableInPolyTime (fun p : ℕ × List ℚ => clearTo p.1 p.2)
      (encPair encUnary ratListEnc) integerListEnc := by
  have l := listGetDWithInput (fst ratListEnc encUnary) (snd ratListEnc encUnary) 0
  exact integerize_poly.comp (mapWith l (snd encUnary ratListEnc) (range.comp (fst encUnary ratListEnc)))

end
end DirectionAffine

attribute [local irreducible] DirectionAffine.choose DirectionAffine.clearTo solve encUnary encBool encPair encList encNat
theorem affineDirection_poly : DirectionPoly affineDirection := by
  have m := (length_list (encList encBool)).comp (snd encUnary Search.tagsEnc)
  exact (ComputableInPolyTime.map DirectionAffine.splitInt_poly).comp
    (DirectionAffine.clearTo_poly.comp (m.prod DirectionAffine.choose_poly))

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.affineDirection_poly
