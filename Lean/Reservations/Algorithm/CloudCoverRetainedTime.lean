import CloudCoverRetained
import CloudCoverLiftTime
import CloudCoverSlotsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Total runtime for the physical purchase program from retained
nodes, head pairs and a column table. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

abbrev marketEnc := encPair familyInputEnc (encList ticketEnc)
abbrev ledgerEnc := encPair (encList pairEnc) (encList receiptEnc)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  layers cover book purchase expand active assignments

theorem retainedPurchase_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (retainedPurchase solve) marketEnc ledgerEnc := by
  have hi := fst familyInputEnc (encList ticketEnc)
  have ht := snd familyInputEnc (encList ticketEnc)
  have hl := layers_time.comp hi.fst'
  unfold retainedPurchase preparedPlan
  exact (purchase_time h).comp (((hl.prod hi.snd'.fst').prod hi.snd'.snd').prod ht)

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.retainedPurchase_time
