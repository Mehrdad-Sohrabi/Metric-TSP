import CloudJointRefundExtra
import CloudJointRefundLocalTime
import CloudWallEntryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for the initial mixed graph -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP OldRows Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10200

section
attribute [local irreducible] encList encPair encNat encUnary encBool encRat
  Due.entries mirror standing supplement safe retained edgePairs

theorem possible_poly : ComputableInPolyTime possible inputCode linksCode := by
  have g := (id' (encIn:=inputCode)).fst'.fst'
  have row := id' (encIn:=Due.entryCode)
  have hit := (ComputableInPolyTime.filter row.snd'.snd'.snd'.fst').comp (Due.entries_poly.comp g)
  exact MarkerBuild.mirror_poly.comp ((ComputableInPolyTime.map row.fst'.fst'.snd'.snd').comp hit)

attribute [local irreducible] possible

theorem includeExtra_poly :
    ComputableInPolyTime (fun x : (Input × Rows) × Index => includeExtra x.1.1 x.1.2 x.2)
      sightCode encBool := by
  have b := (fst referenceCode indexCode).fst'
  have e := snd referenceCode indexCode
  have allowed := bool_or' standing_poly (contains (supplement_poly.comp b) e)
  have nonloop := bool_not.comp (decide_eq' e.fst' e.snd')
  have remote := bool_not.comp (safe_poly.comp (b.prod e))
  have off := bool_not.comp (contains (possible_poly.comp b) e)
  exact bool_and' allowed (bool_and' nonloop (bool_and' remote off))

attribute [local irreducible] includeExtra

theorem extras_poly :
    ComputableInPolyTime (fun x : Input × Rows => extras x.1 x.2)
      referenceCode linksCode :=
  filterWith includeExtra_poly id'
    (binary_pairs.comp (fst inputCode linksCode).fst'.fst'.fst'.fst'.fst'.fst')

attribute [local irreducible] extras

theorem core_poly :
    ComputableInPolyTime (fun x : Input × Rows => core x.1 x.2)
      referenceCode linksCode := by
  have old := (listAppend indexCode).comp (retained_poly.prod extras_poly)
  have spokes := (ComputableInPolyTime.map (id' (encIn:=contactCode)).snd'.snd').comp
    (fst inputCode linksCode).fst'.snd'
  exact (listAppend indexCode).comp (old.prod spokes)

end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.Ready.core_spec
#print axioms Reservations.Paper.Cable.Mate.Refund.core_poly
