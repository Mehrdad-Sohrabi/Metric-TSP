import CloudFlexWiringJob
import CloudJointProgramTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for the simultaneous attachment scan -/
namespace Reservations.Paper.Attach
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 850000

abbrev packetCode := encPair treeCode (encPair linksCode stageCode)

section
attribute [local irreducible] encUnary encNat encList encPair

theorem stagesFor_poly : ComputableInPolyTime stagesFor packetCode stageCode := by
  have hd := snd treeCode (encPair linksCode stageCode)
  have hr := mapWith (listAppend indexCode) hd.fst' hd.snd'
  exact (cons linksCode).comp (hd.fst'.prod hr)

attribute [local irreducible] canonical distinct stagesFor Cable.select

theorem job_poly : ComputableInPolyTime job packetCode jobCode := by
  have hp := fst treeCode (encPair linksCode stageCode)
  have hn := (length_list nodeCode).comp hp.fst'
  exact hp.prod (distinct_poly.comp (mapWith canonical_poly hn stagesFor_poly))

theorem run_poly : ComputableInPolyTime run packetCode linksCode := by
  have hp := fst treeCode (encPair linksCode stageCode)
  have hn := (length_list nodeCode).comp hp.fst'
  exact canonical_poly.comp (hn.prod (select_poly.comp job_poly))
end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.run_poly
