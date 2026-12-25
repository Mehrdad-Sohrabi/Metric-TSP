import CloudCoverCheckout
import CloudCoverRepairTime
import CloudCoverLinked
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Delivered labels and paired repair IDs from the same channel data. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1550000
set_option maxRecDepth 8700

abbrev linkedEnc := encPair ledgerEnc (encList repairEnc)

def paired (p : FeedInput) := repairs p.1.1.1.1.1 p.1.1.2 (feed p).2

def linked (solve : Solver) (q : CheckoutInput) : LinkedDisplay :=
  (checkout solve q,paired q.1)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  checkout feed repairs

theorem paired_time : ComputableInPolyTime paired feedEnc (encList repairEnc) := by
  have g := (fst paidInputCode (encPair ratListEnc (encList pairEnc))).fst'
  exact repairs_time.comp ((g.fst'.fst'.fst'.prod g.snd').prod feed_time.snd')

theorem linked_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (linked solve) checkoutEnc linkedEnc :=
  (checkout_time h).prod (paired_time.comp (fst feedEnc (encList recordCode)))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.linked_time
