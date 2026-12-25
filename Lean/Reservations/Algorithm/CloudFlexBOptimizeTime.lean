import CloudFlexBOptimize
import CloudFlexBProgramTime
import CloudFlexZConstructTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary complexity from the archive and the raw event log -/

namespace Reservations.Paper.Basis
open Flex Cable Flex.Measure Attach Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 9400

abbrev envCode := encPair (encPair fullCode nodesCode) logCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair solve recover locations
attribute [local irreducible] Measure.records omitListed Proposals.Site.uniqueRecords construct

theorem history_poly :
    ComputableInPolyTime (fun p : Environment × Cluster => history p.1 p.2)
      (encPair envCode clusterCode) historyCode := by
  have h := fst envCode clusterCode
  have b := snd envCode clusterCode
  have n := h.fst'.fst'.fst'
  have k := b.snd'.snd'
  have f := filterWith omitListed_poly (n.prod h.fst'.snd') k
  have r := Measure.records_poly.comp ((n.prod k).prod h.snd')
  exact (((h.fst'.fst'.prod b.fst').prod f).prod r)

attribute [local irreducible] history

theorem populate_poly :
    ComputableInPolyTime (fun p : Environment × Cluster => populate p.1 p.2)
      (encPair envCode clusterCode) blockRowCode :=
  (snd envCode clusterCode).prod (solve_poly.comp history_poly)

attribute [local irreducible] populate

theorem optimize_poly : ComputableInPolyTime optimize replayCode materialsCode := by
  have h := fst archiveCode (encList loggedCode)
  have g := recover_poly
  have b := Proposals.Site.uniqueRecords_poly.comp (h.fst'.fst'.prod h.snd'.snd')
  have z := (h.fst'.prod h.snd'.fst').prod (locations_poly.comp g)
  exact h.fst'.prod ((mapWith populate_poly z b).prod g)

theorem wire_poly : ComputableInPolyTime wire replayCode (encPair rowsOfSides nodesCode) :=
  construct_poly.comp optimize_poly

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.wire_poly

