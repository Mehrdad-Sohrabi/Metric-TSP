import CloudCoverProcure
import CloudCoverOppositeTime
import CloudKeepBlueprintTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Full menu of columns at a threshold. The raw data use no
precomputed price table, split witnesses, or dual variables. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500

abbrev CheckoutInput := FeedInput × List Flex.Record
abbrev checkoutEnc := encPair feedEnc (encList recordCode)

def wallInput (p : FeedInput) : WallMenu :=
  ((p.1.1.1.1.1,p.1.1.1.2),(feed p).2,backHeads p)

def checkout (solve : Solver) (q : CheckoutInput) : Display :=
  shop solve (q.1,enumerate (wallInput q.1) q.2)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  shop feed backHeads enumerate

theorem wallInput_time :
    ComputableInPolyTime wallInput feedEnc wallMenuEnc := by
  have book := (fst paidInputCode (encPair ratListEnc (encList pairEnc))).fst'.fst'
  exact (book.fst'.fst'.prod book.snd').prod (feed_time.snd'.prod backHeads_time)

theorem checkout_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (checkout solve) checkoutEnc ledgerEnc := by
  have a := fst feedEnc (encList recordCode)
  have b := snd feedEnc (encList recordCode)
  exact (shop_time h).comp (a.prod (enumerate_poly.comp ((wallInput_time.comp a).prod b)))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.checkout_time
