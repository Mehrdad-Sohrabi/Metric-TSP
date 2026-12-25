import CloudCoverAuction
import CloudCoverOffersTime
import CloudCoverRetainedTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Runtime of the purchase machine on unnumbered column lists. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 900000
set_option maxRecDepth 7600

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  strings slips priceTags retainedPurchase

theorem orderSheet_time : ComputableInPolyTime orderSheet auctionEnc marketEnc := by
  have ha := fst edgeInputCode docketEnc
  have hb := snd edgeInputCode docketEnc
  have hw := strings_time.comp hb.snd'
  have cost := priceTags_time.comp hb.snd'
  exact (ha.prod ((hw.prod hb.fst').prod cost)).prod (slips_time.comp hb.snd')

theorem auction_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (auction solve) auctionEnc ledgerEnc :=
  (retainedPurchase_time h).comp orderSheet_time

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.auction_time
