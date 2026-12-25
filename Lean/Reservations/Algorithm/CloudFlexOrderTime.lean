import CloudFlexOrder
import CloudFlexPoleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The city-ordered family can be constructed by nested traversals
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 480000

section
attribute [local irreducible] encUnary encNat encPair encList

theorem bucket_poly : ComputableInPolyTime
    (fun p : Cells × ℕ => bucket p.1 p.2) (encPair nodesCode encNat) nodesCode := by
  have ht := contains (snd encNat nodeCode) (fst encNat nodeCode)
  exact filterWith ht (snd nodesCode encNat) (fst nodesCode encNat)

theorem byCity_poly : ComputableInPolyTime
    (fun p : ℕ × Cells => byCity p.1 p.2) (encPair encUnary nodesCode) nodesCode :=
  flatMapWith bucket_poly (snd encUnary nodesCode) (binary_range.comp (fst encUnary nodesCode))
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.byCity_poly
