import CloudCoverConcrete
import CloudComparisonFinal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
-- This statement has no schedule input. Instantiate the proof-only class locally.
attribute [local instance] Reservations.Bands.Schedules.fallback


namespace Reservations.Paper.DirectedLP.PhysicalData
theorem concrete_verified : SignGuarantee concrete :=
  concrete_correct Fair.Search.Select.comparison_bound
end Reservations.Paper.DirectedLP.PhysicalData

#print axioms Reservations.Paper.DirectedLP.PhysicalData.concrete_verified
#print axioms Reservations.Paper.DirectedLP.PhysicalData.concrete_poly
