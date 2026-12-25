import CloudFlexYSpread
import CloudFlexYFreeTime
import CloudFlexCheapTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of the diffuse contact tests -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

section
attribute [local irreducible] encNat encRat encUnary encList encPair missing trialRate excess link
attribute [local irreducible] opened shareTest topExcess cheapArc distinctCells difference

theorem smallest_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => smallest p.1 p.2)
      sourceTestCode encBool := by
  have g := fst evaluationCode nodesCode
  have d := missing_poly.comp (g.prod (const false))
  have h := rat_lt' (trialRate_poly.comp g) (const (Column.f + 0.00057))
  have y := rat_lt' (topExcess_poly.comp g) (const 0.084)
  have m := rat_lt' (difference_poly.comp g) (const 0.011)
  have k := bool_and' m (bool_and' y h)
  exact bool_and' shareTest_poly (bool_and' (opened_poly.comp g)
    (bool_and' (rat_lt' (const Column.theta) d) (bool_and' (rat_lt' d (const 0.38)) k)))

theorem loadAt_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => loadAt p.1 p.2)
      targetCode encRat := by
  have g := fst evaluationCode nodeCode
  have u := snd evaluationCode nodeCode
  have a := g.snd'.fst'.fst'
  have x := link_poly.comp (g.fst'.prod (a.fst'.prod u))
  have y := link_poly.comp (g.fst'.prod (a.snd'.prod u))
  exact rat_add' x y

attribute [local irreducible] loadAt

theorem shortfall_poly : ComputableInPolyTime shortfall evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have edges := distinctCells_poly.comp (g.fst'.fst'.fst'.prod g.snd'.snd'.snd')
  have sum := rationalSum_poly.comp (mapWith loadAt_poly id' edges)
  have a := g.snd'.fst'.fst'
  have u := excess_poly.comp (g.prod a.fst')
  have v := excess_poly.comp (g.prod a.snd')
  have m := rat_mul' (const 2) (rat_add' (const 1) trialRate_poly)
  exact rat_sub' (rat_add' (rat_add' m u) v) sum

attribute [local irreducible] shortfall

theorem lightFrom_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => lightFrom p.1 p.2)
      targetCode encBool := by
  have p := fst targetCode nodeCode
  have v := snd targetCode nodeCode
  have m := link_poly.comp (p.fst'.fst'.prod (p.snd'.prod v))
  have test := rat_le' (rat_sub' (const 0.041) (shortfall_poly.comp p.fst')) m
  exact bool_not.comp (seesWith test id' (fst evaluationCode nodeCode).snd'.snd'.snd')

attribute [local irreducible] smallest lightFrom

theorem diffuse_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => diffuse p.1 p.2)
      sourceTestCode encBool := by
  have g := fst evaluationCode nodesCode
  have a := g.snd'.fst'.fst'
  have u := lightFrom_poly.comp (g.prod a.fst')
  have v := lightFrom_poly.comp (g.prod a.snd')
  have small := rat_lt' (shortfall_poly.comp g) (const 0.039)
  exact bool_and' smallest_poly (bool_and' small (bool_and' u v))

attribute [local irreducible] diffuse

theorem dormantSign_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => dormantSign p.1 p.2)
      sourceTestCode encBool := by
  have p := fst evaluationCode nodeCode
  have v := snd evaluationCode nodeCode
  have good := cheapArc_poly.comp (p.fst'.prod (p.snd'.fst'.fst'.fst'.prod v))
  have g := fst evaluationCode nodesCode
  exact bool_and' diffuse_poly (seesWith good g g.snd'.snd'.snd')

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.dormantSign_poly

