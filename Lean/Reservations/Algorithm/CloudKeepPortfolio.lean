import CloudKeepSignedBatch
import CloudKeepMeasuredReplay
import CloudExteriorBranch
import CloudFlexConnectorExact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The joint list passed to the final tour comparison -/
namespace Reservations.Paper.Spread
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM DirectedLP
open Keep.Checked Finset TSPGap Assembly Bands.Schedules
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000
set_option quotPrecheck false

noncomputable def portfolio (mate : More) (sign : Signer) : More :=
  combine pathCandidates (combine Cable.comparisons (combine singleBranch
    (combine measuredTours (combine mate (signedTours sign)))))

theorem portfolio_time {mate : More} {sign : Signer}
    (tm : ComputableInPolyTime mate batchEncoding toursEncoding)
    (ts : SignPoly sign) :
    ComputableInPolyTime (portfolio mate sign) batchEncoding toursEncoding := by
  unfold portfolio
  exact combine_poly pathCandidates_poly (combine_poly Cable.comparisons_poly
    (combine_poly singleBranch_poly (combine_poly measuredTours_time
      (combine_poly tm (signedTours_time ts)))))

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.portfolio_time
