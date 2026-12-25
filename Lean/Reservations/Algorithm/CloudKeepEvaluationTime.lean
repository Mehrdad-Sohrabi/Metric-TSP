import CloudKeepEvaluation
import CloudKeepPrimaryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary running times for trial rates and member differences -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

abbrev evaluationCode := encPair rateCode (encPair locationCode (encPair nodesCode nodesCode))

section
attribute [local irreducible] encUnary encNat encRat encList encPair border pair

theorem chargeB_poly : ComputableInPolyTime chargeB evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have v := g.fst'.fst'
  have a := g.snd'.fst'.fst'
  have c := (flatten encNat).comp g.snd'.fst'.snd'.snd'
  have u := border_poly.comp (v.prod a.fst')
  have b := pair_poly.comp (v.prod a)
  have w := pair_poly.comp (v.prod (a.fst'.prod c))
  exact rat_sub' (rat_sub' u b) w

attribute [local irreducible] chargeB

theorem trialRate_poly : ComputableInPolyTime trialRate evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have a := pair_poly.comp (g.fst'.fst'.prod g.snd'.fst'.fst')
  exact rat_sub' (rat_sub' (const 1) a) chargeB_poly

theorem difference_poly : ComputableInPolyTime difference evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have v := g.fst'.fst'
  have a := g.snd'.fst'.fst'
  have c := (flatten encNat).comp g.snd'.fst'.snd'.snd'
  have t := border_poly.comp (v.prod a.snd')
  have b := pair_poly.comp (v.prod a)
  have w := pair_poly.comp (v.prod (a.snd'.prod c))
  exact rat_sub' (rat_sub' (rat_sub' t b) chargeB_poly) w

theorem excess_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => excess p.1 p.2)
      (encPair evaluationCode nodeCode) encRat := by
  have v := (fst evaluationCode nodeCode).fst'.fst'
  exact rat_sub' (border_poly.comp (v.prod (snd evaluationCode nodeCode))) (const 2)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.trialRate_poly
#print axioms Reservations.Paper.Flex.Measure.difference_poly
