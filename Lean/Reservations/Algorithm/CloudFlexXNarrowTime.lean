import CloudFlexXNarrow
import CloudFlexWalkGuardTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of the two-component test -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1700000
set_option maxRecDepth 8800

abbrev narrowCode := encPair locationInput nodesCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair outside listedIn access

theorem isolatedFrom_poly :
    ComputableInPolyTime (fun p : ((Rate × Location) × Cells) × Cell =>
      isolatedFrom p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair narrowCode nodeCode) encBool := by
  have p := fst narrowCode nodeCode
  have v := p.fst'.fst'
  have r := p.fst'.snd'.snd'.fst'
  have a := snd narrowCode nodeCode
  have S := access_poly.comp ((v.prod r).prod a)
  exact seesWith (bool_not.comp listedIn_poly) (v.fst'.fst'.prod S) p.snd'

attribute [local irreducible] isolatedFrom

theorem narrow_poly :
    ComputableInPolyTime (fun p : Rate × Location => narrow p.1 p.2) locationInput encBool := by
  have l := (snd rateCode locationCode).snd'.fst'
  have K := filterWith outside_poly id' l
  exact bool_not.comp (seesWith isolatedFrom_poly (id'.prod K) K)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.narrow_poly

