import CloudFlexWiringRegional
import CloudFlexWiringMenuTime
import CloudFlexWalkRecordsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial construction of the regional backbones -/
namespace Reservations.Paper.Attach
open Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1300000
set_option maxRecDepth 9100

abbrev blockRowCode := encPair clusterCode rowsOfSides
abbrev regionalInputCode := encPair fullCode logCode

section
attribute [local irreducible] encNat encRat encUnary encPair encList Measure.adjacent Measure.records

theorem allContacts_poly :
    ComputableInPolyTime (fun p : Rate × Cells => allContacts p.1 p.2)
      Measure.entriesCode rowsOfSides := by
  have k := snd rateCode nodesCode
  have block := mapWith (id' (encIn:=sidesCode)) (snd nodesCode nodeCode) (fst nodesCode nodeCode)
  have all := flatMapWith block k k
  exact filterWith Measure.adjacent_poly (fst rateCode nodesCode) all

theorem removedPair_poly : ComputableInPolyTime removedPair locationCode deleteCode := by
  have p := id' (encIn:=locationCode)
  have v := (ComputableInPolyTime.cons nodeCode).comp (p.fst'.snd'.prod (const []))
  exact p.snd'.fst'.prod ((ComputableInPolyTime.cons nodeCode).comp (p.fst'.fst'.prod v))

attribute [local irreducible] allContacts removedPair

theorem regionData_poly :
    ComputableInPolyTime (fun p : (Vectors × List Location) × BlockRow =>
      regionData p.1.1 p.1.2 p.2)
      (encPair regionalInputCode blockRowCode) backboneCode := by
  have h := fst regionalInputCode blockRowCode
  have row := snd regionalInputCode blockRowCode
  have k := row.fst'.snd'.snd'
  have arcs := allContacts_poly.comp ((h.fst'.prod row.fst'.fst').prod k)
  have l := Measure.records_poly.comp ((h.fst'.fst'.prod k).prod h.snd')
  have deletions := (ComputableInPolyTime.map removedPair_poly).comp l
  exact (k.prod arcs).prod (row.snd'.prod deletions)

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.regionData_poly
