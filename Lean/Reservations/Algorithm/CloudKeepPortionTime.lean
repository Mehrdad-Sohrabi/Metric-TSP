import CloudKeepPortions
import CloudFlexTotals
import CloudFlexRouteTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial Turing bounds for rational construction of all link portions -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP SmallCut
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

abbrev fullCode := encPair encUnary (encPair ratListEnc ratListEnc)
abbrev paidCode := encPair encRat sidesCode
abbrev localCode := encPair fullCode paidCode
abbrev positionCode := encPair encUnary encUnary

section
attribute [local irreducible] encUnary encNat encRat encList encPair edgePairs edgeEntry Column.mu

theorem acrossRow_poly :
    ComputableInPolyTime (fun p : PaidRow × ℕ × ℕ => acrossRow p.1 p.2)
      (encPair paidCode positionCode) encBool := by
  have p := (fst paidCode positionCode).snd'
  have i := unary_to_binary.comp (snd paidCode positionCode).fst'
  have j := unary_to_binary.comp (snd paidCode positionCode).snd'
  exact bool_or' (bool_and' (contains p.fst' i) (contains p.snd' j))
    (bool_and' (contains p.fst' j) (contains p.snd' i))

attribute [local irreducible] acrossRow

theorem rawPortion_poly :
    ComputableInPolyTime (fun p : (Vectors × PaidRow) × ℕ × ℕ =>
      rawPortion p.1.1 p.1.2 p.2) (encPair localCode positionCode) partCode := by
  have p := fst localCode positionCode
  have e := snd localCode positionCode
  have n := p.fst'.fst'
  have c := SmallCut.edge_poly n p.fst'.snd'.fst' e.fst' e.snd'
  have x := SmallCut.edge_poly n p.fst'.snd'.snd' e.fst' e.snd'
  have low := rat_lt' c (rat_mul' (const (Column.mu:ℚ)) p.snd'.fst')
  have cross := acrossRow_poly.comp (p.snd'.prod e)
  exact (unary_to_binary.comp e.fst').prod ((unary_to_binary.comp e.snd').prod
    (ComputableInPolyTime.ite (bool_and' cross low) x (const 0)))

attribute [local irreducible] rawPortion

theorem unscaled_poly :
    ComputableInPolyTime (fun p : Vectors × PaidRow => unscaled p.1 p.2) localCode partsCode :=
  mapWith rawPortion_poly id' (SmallCut.pairs_poly.comp (fst fullCode paidCode).fst')

theorem ratio_poly : ComputableInPolyTime ratio partsCode encRat := by
  have b := rationalSum_poly.comp
    (ComputableInPolyTime.map (snd encNat (encPair encNat encRat)).snd')
  exact ite_decide (rat_le' b (const 1)) (const 1) (rat_div' (const 1) b)

theorem scaled_poly :
    ComputableInPolyTime (fun p : ℚ × Part => scaled p.1 p.2)
      (encPair encRat partCode) partCode := by
  have a := fst encRat partCode
  have p := snd encRat partCode
  exact p.fst'.prod (p.snd'.fst'.prod (rat_mul' a p.snd'.snd'))

attribute [local irreducible] unscaled ratio scaled

theorem materialize_poly :
    ComputableInPolyTime (fun p : Vectors × PaidRow => materialize p.1 p.2)
      localCode (encPair sidesCode partsCode) :=
  (snd fullCode paidCode).snd'.prod
    (mapWith scaled_poly (ratio_poly.comp unscaled_poly) unscaled_poly)

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.materialize_poly
