import CloudFlexXFar
import CloudFlexXHighTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial-time far-offer flags -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 1800000
set_option maxRecDepth 8100

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn link
attribute [local irreducible] opened tall lesser branched availableFrom

theorem wantsFar_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => wantsFar p.1 p.2)
      sourceTestCode encBool := by
  have g := fst evaluationCode nodesCode
  have avail := availableFrom_poly.comp (id'.prod (lesser_poly.comp g))
  exact bool_and' (tall_poly.comp g) (bool_and' (bool_not.comp branched_poly)
    (bool_and' (opened_poly.comp g) (bool_not.comp avail)))

theorem farLink_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => farLink p.1 p.2)
      targetCode encBool := by
  have g := fst evaluationCode nodeCode
  have u := snd evaluationCode nodeCode
  have hm := listedIn_poly.comp ((g.fst'.fst'.fst'.prod g.snd'.fst'.snd'.snd').prod u)
  have hr := link_poly.comp (g.fst'.prod ((lesser_poly.comp g).prod u))
  exact bool_and' hm (rat_lt' (const 0) hr)

attribute [local irreducible] wantsFar farLink

theorem farSign_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => farSign p.1 p.2)
      sourceTestCode encBool := by
  have g := fst evaluationCode nodesCode
  exact bool_and' wantsFar_poly (seesWith farLink_poly g g.snd'.snd'.snd')
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.farSign_poly

