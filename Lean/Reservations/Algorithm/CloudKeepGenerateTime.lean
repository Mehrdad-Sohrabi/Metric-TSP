import CloudKeepGenerate
import CloudKeepLocalTime
import CloudKeepFlagTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Generating the site records without secondary-branch or owner inputs -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 900000

section
attribute [local irreducible] encUnary encNat encRat encList encPair siteData listedIn

theorem automatic_poly :
    ComputableInPolyTime (fun p : Cells × Evaluation => automatic p.1 p.2)
      (encPair nodesCode evaluationCode) Sign.siteCode := by
  have k := fst nodesCode evaluationCode
  have g := snd nodesCode evaluationCode
  have a := g.fst'.fst'.fst'.prod k
  have b := g.snd'.fst'.fst'
  have left := listedIn_poly.comp (a.prod b.fst')
  have right := listedIn_poly.comp (a.prod b.snd')
  exact siteData_poly.comp ((g.prod k).prod ((left.prod right).prod (const false)))

theorem generate_poly :
    ComputableInPolyTime (fun p : Cells × List Evaluation => generate p.1 p.2)
      (encPair nodesCode (encList evaluationCode)) (encList Sign.siteCode) :=
  mapWith automatic_poly (fst nodesCode (encList evaluationCode))
    (snd nodesCode (encList evaluationCode))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.generate_poly
