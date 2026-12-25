import CloudCoverZero
import CloudCoverLookupTime
import CloudKeepEdgeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Building the free edge list from the tree and the rational
matrix. Matrix indexing uses a binary bound. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

open Flex
abbrev priceCode := encPair encNat ratListEnc
abbrev mstCode := encPair priceCode (encList pairEnc)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem matrixAt_time :
    ComputableInPolyTime (fun p : MatrixInput × Pair => matrixAt p.1 p.2)
      (encPair priceCode pairEnc) encRat := by
  have hm := fst priceCode pairEnc
  have he := snd priceCode pairEnc
  have index := binary_add' (binary_mul' he.fst' hm.fst') he.snd'
  exact lookup_time.comp (hm.snd'.prod index)

theorem orientations_time : ComputableInPolyTime orientations pairEnc rowsOfSides := by
  have x := one_addr (fst encNat encNat)
  have y := one_addr (snd encNat encNat)
  exact (cons sidesCode).comp ((x.prod y).prod ((cons sidesCode).comp ((y.prod x).prod (const []))))

attribute [local irreducible] matrixAt orientations

theorem freeEdges_time :
    ComputableInPolyTime (fun p : MatrixInput × Edges => freeEdges p.1 p.2)
      mstCode rowsOfSides := by
  have hm := fst priceCode (encList pairEnc)
  have ht := snd priceCode (encList pairEnc)
  have hl := filterWith (is_zero_time.comp matrixAt_time) hm ht
  exact flatMapWith (orientations_time.comp (snd encBool pairEnc)) (const true) hl

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.freeEdges_time
