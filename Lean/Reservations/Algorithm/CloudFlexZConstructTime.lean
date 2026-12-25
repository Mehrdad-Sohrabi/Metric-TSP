import CloudFlexZConstruct
import CloudFlexZIdentifyTime
import CloudFlexWiringRegionalTime
import CloudFlexWiringFinishTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Deterministic binary polynomial time for the attachment program -/
namespace Reservations.Paper.Attach
open Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500

abbrev materialsCode := encPair fullCode (encPair (encList blockRowCode) summariesCode)

section
attribute [local irreducible] encRat encNat encUnary encList encPair
attribute [local irreducible] locations regionData realize Measure.entries

theorem construct_poly :
    ComputableInPolyTime construct materialsCode (encPair rowsOfSides nodesCode) := by
  have w := id' (encIn:=materialsCode)
  have t := w.snd'.fst'
  have g := w.snd'.snd'
  have b := (ComputableInPolyTime.map (fst clusterCode rowsOfSides)).comp t
  have p := locations_poly.comp g
  have entries := entries_poly.comp (w.fst'.fst'.prod g)
  have regions := mapWith regionData_poly (w.fst'.prod p) t
  exact realize_poly.comp ((w.fst'.prod b).prod (entries.prod regions))

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.construct_poly

