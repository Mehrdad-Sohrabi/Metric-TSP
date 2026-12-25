import CloudFlexWalkRecords
import CloudFlexWalkContribTime
import CloudKeepHistoryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Complexity of collecting deletion records and active targets -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1450000
set_option maxRecDepth 8400

abbrev logCode := encList locationCode
abbrev activeCode := encPair logCode evaluationCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair listedIn contributors

theorem records_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × List Location => records p.1.1 p.1.2 p.2)
      (encPair bookCode logCode) logCode := by
  have n := fst bookCode locationCode
  have u := (snd bookCode locationCode).fst'.fst'
  exact filterWith (listedIn_poly.comp (n.prod u)) (fst bookCode logCode) (snd bookCode logCode)

theorem locations_poly :
    ComputableInPolyTime locations (encList evaluationCode) logCode :=
  ComputableInPolyTime.map (id' (encIn:=evaluationCode)).snd'.fst'

attribute [local irreducible] records

theorem activeAt_poly :
    ComputableInPolyTime (fun p : List Location × Evaluation => activeAt p.1 p.2)
      activeCode nodesCode := by
  have g := snd logCode evaluationCode
  have P := fst logCode evaluationCode
  have h := records_poly.comp ((g.fst'.fst'.fst'.prod g.snd'.snd'.fst').prod P)
  exact contributors_poly.comp ((g.fst'.prod g.snd'.snd'.snd').prod h)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.activeAt_poly
