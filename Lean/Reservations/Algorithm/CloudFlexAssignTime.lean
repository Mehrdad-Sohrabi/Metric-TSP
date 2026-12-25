import CloudFlexAssign
import CloudFlexRiseTime
import CloudKeepEvaluationTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary time for the ordinary direction test -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column Grid
set_option maxHeartbeats 1750000
set_option maxRecDepth 8400

abbrev sourceTestCode := encPair evaluationCode nodesCode
abbrev assignmentCode := encPair sourceTestCode sidesCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair adjacent listedIn
attribute [local irreducible] clock increment trialRate link

theorem portionRate_poly : ComputableInPolyTime portionRate encRat encRat :=
  minPoly (const 1) (rat_div' (rat_mul' (const scQ) id') (rat_sub' (const 1) id'))

attribute [local irreducible] portionRate

theorem canAssign_poly :
    ComputableInPolyTime (fun x : (Evaluation × Cells) × Arc => canAssign x.1.1 x.1.2 x.2)
      assignmentCode encBool := by
  have p := fst sourceTestCode sidesCode
  have g := p.fst'
  have a := snd sourceTestCode sidesCode
  have z := trialRate_poly.comp g
  have α := portionRate_poly.comp z
  have data := ((g.fst'.prod g.snd'.fst').prod g.snd'.snd'.snd').prod a.snd'
  have t := clock_poly.comp data
  have m := link_poly.comp (g.fst'.prod a)
  have r := increment_poly.comp data
  have contributes := listedIn_poly.comp ((g.fst'.fst'.fst'.prod p.snd').prod a.snd')
  have edge := adjacent_poly.comp (g.fst'.prod a)
  have covered := rat_le' (rat_sub' (const 1) z) (rat_add' t m)
  have priced := rat_le' r (rat_sub' (rat_mul' α m) (rat_mul' (rat_sub' (const 1) α) t))
  exact bool_and' contributes (bool_and' (rat_lt' (const 0) r)
    (bool_and' edge (bool_and' covered priced)))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.canAssign_poly
