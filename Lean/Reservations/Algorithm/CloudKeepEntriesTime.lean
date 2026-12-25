import CloudKeepEntries
import CloudKeepCreditTime
import CloudKeepEdgeTime
import CloudFlexRouteTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for the wall records -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500

abbrev sourcesCode := encPair flagsCode (encPair volumesCode routesCode)
abbrev clusterCode := encPair encRat (encPair nodeCode nodesCode)
abbrev recordCode := encPair nodeCode (encPair treeCode (encPair signalsCode encRat))

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem entry_poly :
    ComputableInPolyTime (fun p : Sources × Cluster => entry p.1 p.2)
      (encPair sourcesCode clusterCode) recordCode := by
  have a := fst sourcesCode clusterCode
  have b := (snd sourcesCode clusterCode).snd'
  have u := a.snd'.snd'
  have sides := mapWith (snd encBool routeCode).fst' (const true) u
  have tree := edgeTable_poly.comp ((a.fst'.fst'.fst'.prod b.snd').prod sides)
  have signal := signals_poly.comp ((a.fst'.fst'.prod b.fst').prod u)
  have amount := gateAmount_poly.comp ((a.fst'.prod b.fst').prod a.snd'.fst')
  exact b.fst'.prod (tree.prod (signal.prod amount))

theorem entries_poly :
    ComputableInPolyTime (fun p : Sources × List Cluster => entries p.1 p.2)
      (encPair sourcesCode (encList clusterCode)) (encList recordCode) :=
  mapWith entry_poly (fst sourcesCode (encList clusterCode)) (snd sourcesCode (encList clusterCode))

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.entries_poly
