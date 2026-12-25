import CloudKeepIdentify
import CloudKeepEntriesTime
import CloudKeepPortionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Parent lookup for unpriced child edges -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

abbrev libraryCode := encPair encUnary (encList clusterCode)

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem identifies_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell) × Cluster => identifies p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary nodeCode) clusterCode) encBool := by
  have a := fst (encPair encUnary nodeCode) clusterCode
  have b := snd (encPair encUnary nodeCode) clusterCode
  exact listedIn_poly.comp ((a.fst'.prod b.snd'.snd').prod a.snd')

theorem lookup_poly :
    ComputableInPolyTime (fun p : (ℕ × List Cluster) × Cell × Cell => lookup p.1.1 p.1.2 p.2)
      (encPair libraryCode sidesCode) paidCode := by
  have a := fst libraryCode sidesCode
  have e := snd libraryCode sidesCode
  have hits := filterWith identifies_poly (a.fst'.prod e.fst') a.snd'
  have first := listHeadDWithInput hits (const ((0,[],[]) : Cluster))
  exact first.fst'.prod e

theorem identify_poly :
    ComputableInPolyTime (fun p : (ℕ × List Cluster) × Sides => identify p.1.1 p.1.2 p.2)
      (encPair libraryCode rowsOfSides) (encList paidCode) :=
  mapWith lookup_poly (fst libraryCode rowsOfSides) (snd libraryCode rowsOfSides)

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.identify_poly
