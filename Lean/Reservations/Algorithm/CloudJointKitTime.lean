import CloudJointKit
import CloudJointBandsTime
import CloudJointResultTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Cost of the band, ordinary and connector replays together -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 7900

abbrev outputRowCode := encPair pairRowCode linksCode
abbrev bandsCode := encList bandCode
abbrev panelCode := encPair (encList outputRowCode) entriesCode
abbrev paperCode := encPair bandsCode panelCode
abbrev sheetCode := encPair linksCode paperCode

section
attribute [local irreducible] encPair encNat encList encUnary

theorem keepBase_poly : ComputableInPolyTime (fun p : Rows × Rows => keepBase p.1 p.2)
    (encPair linksCode linksCode) linksCode := by
  have test := bool_not.comp (contains (fst linksCode indexCode) (snd linksCode indexCode))
  exact filterWith test (snd linksCode linksCode) (fst linksCode linksCode)

theorem startEdges_poly : ComputableInPolyTime startEdges sheetCode linksCode := by
  have base := fst linksCode paperCode
  have p := snd linksCode paperCode
  have old := keepBase_poly.comp (base.prod (collect_poly.comp p.fst'))
  have y := (ComputableInPolyTime.map (snd pairRowCode linksCode)).comp p.snd'.fst'
  exact (listAppend indexCode).comp (old.prod ((flatten indexCode).comp y))

attribute [local irreducible] keepBase startEdges

theorem unpack_poly : ComputableInPolyTime unpack sheetCode routineCode := by
  have p := (snd linksCode paperCode).snd'
  have rows := (ComputableInPolyTime.map (fst pairRowCode linksCode)).comp p.fst'
  exact (startEdges_poly.prod rows).prod p.snd'

theorem runBatch_poly {α : Type} {e : α ↪ List Bool}
    {count : α → ℕ} {data : α × History → Sheet}
    (hc : ComputableInPolyTime count e encUnary)
    (hd : ComputableInPolyTime data (encPair e historyCode) sheetCode) :
    ComputableInPolyTime (runBatch count data) e answerCode :=
  result_poly hc (unpack_poly.comp hd)

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.runBatch_poly
