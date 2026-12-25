import CloudCoverBack
import CloudCoverChainTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reverse endpoints are obtained by searching the paid rows for
the unique reversed pair, or by reading the singleton for a free row. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500

theorem backHeads_eq : backHeads = fun p : FeedInput =>
    (p.1.2.map (reverseChannel p.1) ++
      (freeEdges (p.1.1.1.1.1,p.2.1) p.2.2).map Prod.snd) := by
  funext p
  simp only [backHeads,binder,List.map_append,List.map_map,Function.comp_def,bindBack]

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  readHead endpoint paidEdges freeEdges paidRow

theorem reverseChannel_time :
    ComputableInPolyTime (fun p : PaidInput × Route => reverseChannel p.1 p.2)
      (encPair paidInputCode routeCode) nodeCode :=
  (listGetDWithInput paidRow_poly (const 0) ([],[])).snd'

theorem backHeads_time :
    ComputableInPolyTime backHeads feedEnc (encList nodeCode) := by
  rw [backHeads_eq]
  have h := fst paidInputCode (encPair ratListEnc (encList pairEnc))
  have x := snd paidInputCode (encPair ratListEnc (encList pairEnc))
  have n := unary_to_binary.comp h.fst'.fst'.fst'.fst'
  have f := freeEdges_time.comp ((n.prod x.fst').prod x.snd')
  have u := mapWith reverseChannel_time h h.snd'
  have v := mapWith (snd encUnary sidesCode).snd' (const 0) f
  exact (listAppend nodeCode).comp (u.prod v)

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.backHeads_time
