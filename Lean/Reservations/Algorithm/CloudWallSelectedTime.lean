import CloudWallSelected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for selecting the contacts and their sites. -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Flex Flex.Measure
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

section
attribute [local irreducible] encList encPair encRat encNat encUnary encBool
attribute [local irreducible] tall trialRate primaryExcess secondaryExcess
attribute [local irreducible] highTarget largePart activeAt locations

theorem alpha_poly : ComputableInPolyTime Sites.α encRat encRat := by
  have z := id' (encIn:=encRat)
  exact ite_decide (rat_lt' z (const Sites.zc))
    (rat_div' (rat_mul' (const Sites.q) z) (rat_sub' (const 1) z)) (const 1)

attribute [local irreducible] Sites.α

theorem line_poly : ComputableInPolyTime
    (fun p : ℚ × ℚ => Sites.spokeLine p.1 p.2) (encPair encRat encRat) encRat := by
  have z := fst encRat encRat
  have ex := snd encRat encRat
  have b := rat_sub' (rat_add' (rat_add' (const 1) z) ex) (const 0.283)
  have a := rat_sub' (rat_mul' (alpha_poly.comp z) b) (const 1.101)
  exact rat_sub' (rat_mul' (const Sites.lam) a)
    (rat_mul' (const Sites.lambdaS) (rat_add' z (const 0.07220)))

attribute [local irreducible] Sites.spokeLine

theorem forecast_poly : ComputableInPolyTime forecast evaluationCode encRat :=
  line_poly.comp (trialRate_poly.prod (rat_add' primaryExcess_poly secondaryExcess_poly))

attribute [local irreducible] forecast

theorem selected_poly : ComputableInPolyTime selected evaluationCode encBool :=
  bool_and' tall_poly (bool_and' (rat_le' (const 0.61) trialRate_poly)
    (bool_and' (rat_le' trialRate_poly (const 0.70)) (rat_lt' (const 0) forecast_poly)))

theorem fundedChild_poly : ComputableInPolyTime
    (fun p : (Evaluation × Cells) × Cell => fundedChild p.1.1 p.1.2 p.2)
    (encPair sourceTestCode nodeCode) encBool := by
  have own := (fst sourceTestCode nodeCode).fst'.prod (snd sourceTestCode nodeCode)
  exact bool_and' highTarget_poly (rat_lt' (const 0) (largePart_poly.comp own))

attribute [local irreducible] fundedChild

theorem charged_poly : ComputableInPolyTime
    (fun p : List Evaluation × Evaluation => charged p.1 p.2)
    dueAtCode nodesCode := by
  have p := fst traceCode evaluationCode
  have g := snd traceCode evaluationCode
  have K := activeAt_poly.comp ((locations_poly.comp p).prod g)
  exact filterWith fundedChild_poly (g.prod K) K
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.selected_poly
#print axioms Reservations.Paper.Due.charged_poly
