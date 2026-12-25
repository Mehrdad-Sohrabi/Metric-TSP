import CloudFlexStaticRank
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial comparison of the three schedule coordinates -/
namespace Reservations.Paper.Cable.OldRows
open Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1250000
set_option maxRecDepth 9600

abbrev sourceCode := encPair evaluationCode keysCode
abbrev sourcesCode := encList sourceCode
abbrev keyCode := encPair encRat indexCode

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool distinctCells

theorem smaller_poly : ComputableInPolyTime
    (fun p : City × ℕ => smaller p.1 p.2) (encPair nodeCode encNat) encBool := by
  have test := bool_not.comp (binary_lt' (fst encNat encNat) (snd encNat encNat))
  exact (listIsEmpty' encNat).comp (filterWith test (snd nodeCode encNat) (fst nodeCode encNat))

theorem least_poly : ComputableInPolyTime
    (fun p : ℕ × City => least p.1 p.2) (encPair encUnary nodeCode) encNat := by
  have all := binary_range.comp (fst encUnary nodeCode)
  have ok := filterWith smaller_poly (snd encUnary nodeCode) all
  exact unary_to_binary.comp ((length_list encNat).comp ok)

theorem stamp_poly : ComputableInPolyTime stamp evaluationCode keyCode := by
  have g := id' (encIn:=evaluationCode)
  have n := g.fst'.fst'.fst'
  have data := g.snd'.fst'
  have rest := distinctCells_poly.comp (n.prod data.snd'.fst')
  have size := unary_to_binary.comp ((length_list nodeCode).comp rest)
  exact g.fst'.snd'.prod (size.prod (least_poly.comp (n.prod data.fst'.fst')))

theorem lowerStamp_poly : ComputableInPolyTime
    (fun p : Stamp × Stamp => lowerStamp p.1 p.2) (encPair keyCode keyCode) encBool := by
  have a := fst keyCode keyCode
  have b := snd keyCode keyCode
  have e := binary_lt' a.snd'.snd' b.snd'.snd'
  have t := bool_or' (binary_lt' a.snd'.fst' b.snd'.fst')
    (bool_and' (decide_eq' a.snd'.fst' b.snd'.fst') e)
  exact bool_or' (rat_lt' a.fst' b.fst') (bool_and' (decide_eq' a.fst' b.fst') t)

attribute [local irreducible] stamp lowerStamp

theorem priorSite_poly : ComputableInPolyTime
    (fun p : Source × Source => priorSite p.1 p.2) (encPair sourceCode sourceCode) encBool := by
  have a := stamp_poly.comp (fst sourceCode sourceCode).fst'
  have b := stamp_poly.comp (snd sourceCode sourceCode).fst'
  exact lowerStamp_poly.comp (a.prod b)

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.priorSite_poly

