import CloudFlexXPoint
import CloudFlexXBranchTime
import CloudFlexWalkRecordsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of witness activation -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

abbrev witnessArg := encPair logCode sourceTestCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn link adjacent equalCity
attribute [local irreducible] safeStep protectedAt records outside primary narrow
attribute [local irreducible] tall branched difference trialRate

theorem protects_poly :
    ComputableInPolyTime (fun p : History × Arc => protects p.1 p.2)
      (encPair historyCode sidesCode) encBool := by
  have h := fst historyCode sidesCode
  have a := snd historyCode sidesCode
  have F := h.fst'.snd'
  have k := h.fst'.fst'.prod a
  have last := protectedAt_poly.comp ((h.fst'.prod F).prod a)
  have lost := seesWith (bool_not.comp safeStep_poly) k h.snd'
  exact bool_and' (adjacent_poly.comp k) (bool_and' last (bool_not.comp lost))

attribute [local irreducible] protects

theorem securedAt_poly :
    ComputableInPolyTime (fun p : History × Cell => securedAt p.1 p.2)
      (encPair historyCode nodeCode) encBool := by
  have h := fst (encPair historyCode nodeCode) nodeCode
  have a := snd (encPair historyCode nodeCode) nodeCode
  have ok := protects_poly.comp (h.fst'.prod (h.snd'.prod a))
  exact seesWith ok id' (fst historyCode nodeCode).fst'.snd'

theorem recordOf_poly :
    ComputableInPolyTime (fun p : List Location × Evaluation => recordOf p.1 p.2)
      activeCode historyCode := by
  have g := snd logCode evaluationCode
  have P := fst logCode evaluationCode
  have h := records_poly.comp ((g.fst'.fst'.fst'.prod g.snd'.snd'.fst').prod P)
  exact (g.fst'.prod g.snd'.snd'.snd').prod h

theorem outlying_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => outlying p.1 p.2)
      targetCode encBool := by
  have g := fst evaluationCode nodeCode
  have u := snd evaluationCode nodeCode
  have p := g.snd'.fst'
  have listed := listedIn_poly.comp ((g.fst'.fst'.fst'.prod p.snd'.fst').prod u)
  exact bool_and' listed (outside_poly.comp ((g.fst'.prod p).prod u))

theorem lone_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => lone p.1 p.2)
      targetCode encBool := by
  have g := fst evaluationCode nodeCode
  have u := snd evaluationCode nodeCode
  have p := g.snd'.fst'
  have k := filterWith outside_poly (g.fst'.prod p) p.snd'.fst'
  have first := fst inclusionCode nodeCode
  have second := snd inclusionCode nodeCode
  have test := equalCity_poly.comp ((first.fst'.prod second).prod first.snd')
  exact bool_not.comp (seesWith (bool_not.comp test) (g.fst'.fst'.fst'.prod u) k)

theorem lightLoad_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => lightLoad p.1 p.2)
      targetCode encBool := by
  have g := fst evaluationCode nodeCode
  have u := snd evaluationCode nodeCode
  have a := g.snd'.fst'.fst'
  have x := link_poly.comp (g.fst'.prod (a.fst'.prod u))
  have y := link_poly.comp (g.fst'.prod (a.snd'.prod u))
  have m := rat_add' x y
  exact bool_and' (rat_lt' (const 0) m) (rat_lt' m (const 1))

attribute [local irreducible] securedAt recordOf outlying lone lightLoad

theorem paidPoint_poly :
    ComputableInPolyTime (fun p : (List Location × Evaluation) × Cell => paidPoint p.1.1 p.1.2 p.2)
      (encPair activeCode nodeCode) encBool := by
  have h := fst activeCode nodeCode
  have u := snd activeCode nodeCode
  have a := h.snd'.prod u
  have sec := securedAt_poly.comp ((recordOf_poly.comp h).prod u)
  exact bool_and' (outlying_poly.comp a) (bool_and' (lone_poly.comp a)
    (bool_and' (bool_not.comp sec) (lightLoad_poly.comp a)))

theorem secondCase_poly : ComputableInPolyTime secondCase evaluationCode encBool := by
  have h := id' (encIn:=evaluationCode)
  have p := h.fst'.prod h.snd'.fst'
  exact bool_and' (narrow_poly.comp p) (bool_not.comp (primary_poly.comp p))

attribute [local irreducible] paidPoint secondCase

theorem witnessSign_poly :
    ComputableInPolyTime (fun p : List Location × Evaluation × Cells =>
      witnessSign p.1 p.2.1 p.2.2) witnessArg encBool := by
  have P := fst logCode sourceTestCode
  have h := snd logCode sourceTestCode
  have g := h.fst'
  have near := (rat_le' difference_poly trialRate_poly).comp g
  have pt := seesWith paidPoint_poly (P.prod g) g.snd'.snd'.snd'
  exact bool_and' (tall_poly.comp g) (bool_and' (bool_not.comp (branched_poly.comp h))
    (bool_and' (secondCase_poly.comp g) (bool_and' near pt)))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.witnessSign_poly

