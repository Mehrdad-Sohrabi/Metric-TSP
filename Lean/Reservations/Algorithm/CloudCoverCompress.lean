import CloudCoverCompressionTime
import CloudDirectionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact bounded-moment compression with an integer mass
representation and additive control of each output bit length. -/
namespace Reservations.Paper.Fair.Search

def compress : Compression := Reduce.compress affineDirection

theorem compress_exact : CompressionExact compress :=
  Reduce.compress_exact affineDirection_exact

theorem compress_growth : CompressionGrowth compress :=
  Reduce.compress_growth affineDirection_exact affineDirection_poly

theorem compress_poly : CompressionPoly compress :=
  Reduce.compress_poly affineDirection_exact affineDirection_poly

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.compress_exact
#print axioms Reservations.Paper.Fair.Search.compress_growth
#print axioms Reservations.Paper.Fair.Search.compress_poly
