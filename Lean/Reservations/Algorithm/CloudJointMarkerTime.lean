import CloudJointMarkerPass
import CloudJointResultTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit cost of the marker pass -/
namespace Reservations.Paper.Cable.MarkerPass
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
abbrev recordCode := encPair entryCode indexCode
abbrev recordsCode := encList recordCode
abbrev programCode := encPair ordinaryCode recordsCode
abbrev prepareCode := encPair programCode historyCode

section
attribute [local irreducible] encPair encList encUnary encNat

theorem stub_poly : ComputableInPolyTime stub recordCode entryCode := by
  have t := fst entryCode indexCode
  have e := snd entryCode indexCode
  exact t.fst'.prod ((e.prod t.snd'.fst'.snd').prod t.snd'.snd')

theorem returned_poly :
    ComputableInPolyTime (fun q : Program × History => returned q.1 q.2)
      prepareCode linksCode := by
  have t := fst programCode historyCode
  have s := snd programCode historyCode
  have stubs := (ComputableInPolyTime.map stub_poly).comp t.snd'
  have off := filterWith (bool_not.comp live_poly) s stubs
  exact (ComputableInPolyTime.map (snd encNat contentCode).fst'.fst').comp off

theorem build_poly : ComputableInPolyTime build prepareCode routineCode := by
  have t := fst programCode historyCode
  have start := (listAppend indexCode).comp (t.fst'.fst'.prod returned_poly)
  have entries := (ComputableInPolyTime.map (fst entryCode indexCode)).comp t.snd'
  exact (start.prod t.fst'.snd').prod entries

theorem run_poly : ComputableInPolyTime run programCode answerCode :=
  result_poly ((length_list recordCode).comp (snd ordinaryCode recordsCode)) build_poly

end
end Reservations.Paper.Cable.MarkerPass
#print axioms Reservations.Paper.Cable.MarkerPass.run_poly
