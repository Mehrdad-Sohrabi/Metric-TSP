import CloudKeepReserve
import CloudKeepAimTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial cost of all direction reservations -/
namespace Reservations.Paper.Basis.Sections
open Flex Flex.Measure ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

abbrev blockListEnc := encList blockEnc
abbrev sceneEnc := encPair historyCode rollEnc

section
attribute [local irreducible] encNat encRat encUnary encList encPair tests branches district delegates

theorem sectionAt_poly :
    ComputableInPolyTime (fun p : (History × List Row) × Row =>
      sectionAt p.1.1 p.1.2 p.2) (encPair sceneEnc rowEnc) blockEnc := by
  have a := fst sceneEnc rowEnc
  have h := a.fst'
  have k := district_poly.comp (h.fst'.prod (snd sceneEnc rowEnc).fst'.fst')
  have t := branches_poly.comp ((h.fst'.fst'.fst'.fst'.prod k).prod a.snd')
  exact k.prod (t.prod (tests_poly.comp (h.prod (k.prod t))))

theorem divide_poly :
    ComputableInPolyTime (fun p : History × List Row => divide p.1 p.2)
      sceneEnc blockListEnc :=
  mapWith sectionAt_poly id' (delegates_poly.comp ((fst historyCode rollEnc).fst'.prod
    (snd historyCode rollEnc)))

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.divide_poly
