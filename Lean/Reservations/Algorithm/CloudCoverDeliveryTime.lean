import CloudCoverDelivery
import CloudCoverSplitTime
import CloudCoverOrdinaryTime
import CloudCoverAuctionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The whole cover algorithm as a polynomial-time program from
the geometric records, raw arm proposals and exact distances. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1450000
set_option maxRecDepth 8000

abbrev MarketData := (MatrixInput × ℕ) × Cells × Sides
abbrev PurchaseData := MarketData × Sides × List Proposal
abbrev bundlesEnc := encPair rowsOfSides (encList proposalEnc)
abbrev purchaseDataEnc := encPair ordinaryInputEnc bundlesEnc

def feedOffers (q : PurchaseData) :=
  assembleOffers q.1.1.1 q.1.1.2 q.1.2.1 q.2.1 q.1.2.2 q.2.2

def procure (solve : Solver) (q : PurchaseData) : Display := auction solve (feedOffers q)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  splitBid ordinary directionList auction

theorem feedOffers_time : ComputableInPolyTime feedOffers purchaseDataEnc auctionEnc := by
  have p := fst ordinaryInputEnc bundlesEnc
  have h := snd ordinaryInputEnc bundlesEnc
  have hw := mapWith splitBid_time p.fst'.fst' h.snd'
  have hb := (listAppend bidEnc).comp ((ordinary_time.comp p).prod hw)
  have hi := (p.fst'.fst'.fst'.prod p.snd'.fst').prod h.fst'
  exact hi.prod ((directionList_time.comp p.snd'.snd').prod hb)

theorem procure_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (procure solve) purchaseDataEnc ledgerEnc :=
  (auction_time h).comp feedOffers_time

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.procure_time
