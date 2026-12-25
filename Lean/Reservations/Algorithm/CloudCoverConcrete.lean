import CloudProjectionFinal
import CloudSecondBridge
import CloudCoverCanonicalSignerTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Complete polynomial-time signed repair program. The remaining
pricing input is stated solely in terms of the local refresh law. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Fair.Search SignedJoin

def concrete : Signer := signer projectRows (Select.outputs exactSolver compress)

theorem concrete_poly : SignPoly concrete :=
  signer_poly projectRows_poly second_poly

theorem concrete_correct (h : Select.ComparisonBound) : SignGuarantee concrete :=
  signer_correct projectRows_correct (second_of_comparison h)

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.concrete_poly
#print axioms Reservations.Paper.DirectedLP.PhysicalData.concrete_correct
