import CloudFlexXBranch
import CloudFlexXNarrowTime
import CloudFlexHighTime
import CloudKeepLocalTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for branch flags -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 8800

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn equalCity
attribute [local irreducible] highTarget trialRate narrow opened tall greater difference

theorem branched_poly : ComputableInPolyTime (fun p : Evaluation × Cells => branched p.1 p.2)
    sourceTestCode encBool := by
  have g := (fst sourceTestCode nodeCode).fst'
  have u := snd sourceTestCode nodeCode
  have inside := listedIn_poly.comp ((g.fst'.fst'.fst'.prod g.snd'.fst'.snd'.snd').prod u)
  have pos := bool_and' highTarget_poly (bool_not.comp inside)
  exact seesWith pos id' (snd evaluationCode nodesCode)

theorem early_poly : ComputableInPolyTime early evaluationCode encBool := by
  have g := id' (encIn:=evaluationCode)
  have small := narrow_poly.comp (g.fst'.prod g.snd'.fst')
  exact bool_and' tall_poly (bool_and' (rat_le' trialRate_poly (const 0.260)) small)

theorem upperTest_poly : ComputableInPolyTime upperTest evaluationCode encBool :=
  bool_and' tall_poly (bool_and' (rat_le' trialRate_poly (const 0.5)) opened_poly)

attribute [local irreducible] branched upperTest early

theorem takesLarge_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => takesLarge p.1 p.2)
      sourceTestCode encBool := by
  have g := fst evaluationCode nodesCode
  have first := equalCity_poly.comp ((g.fst'.fst'.fst'.prod
    (greater_poly.comp g)).prod g.snd'.fst'.fst'.fst')
  have near := (rat_le' difference_poly trialRate_poly).comp g
  have low := bool_and' (early_poly.comp g) (bool_or' near first)
  have up := bool_and' (upperTest_poly.comp g) near
  exact bool_and' (bool_not.comp branched_poly) (bool_or' up low)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.takesLarge_poly

