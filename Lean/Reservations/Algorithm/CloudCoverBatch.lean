import CloudCoverRoutes
import CloudKeepBatch
import CloudCoverPackage
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! One purchase per row of the finite retention agenda. The
calendar points and geometric witnesses need not be computed
from any of the fitted real-valued cost bounds. -/
namespace Reservations.Paper.DirectedLP
open MetricTSP Turing Turing.MultiTapeTM ComputableInPolyTime ShiftMachine SmallCut
set_option maxHeartbeats 2300000
set_option maxRecDepth 9100

abbrev Tape := Keep.Batch × Edges
abbrev tapeEnc := encPair Keep.batchEnc (encList pairEnc)
abbrev pointEnc := encPair encRat toursEncoding

def guided (p : Tape) (a : ℚ × Nodes) : CheckoutInput :=
  let v := Keep.inputs p.1
  let n := v.1.1.1.1
  let r := v.1.1.2
  let cs := v.1.1.1.2.1
  let E := Keep.withExtremes n a.2
  ((((((n,r),E),cs),Flex.channelsOf v),p.1.1.1.1.1.1.2,p.2),Flex.assemble v)

def purchases (solve : Solver) (p : Tape × List (ℚ × Nodes)) : List LinkedDisplay :=
  p.2.map fun a => linked solve (guided p.1 a)

section
attribute [local irreducible] encUnary encNat encRat encList encPair
  linked Flex.channelsOf Flex.assemble Keep.inputs Keep.withExtremes

theorem guided_poly :
    ComputableInPolyTime (fun p : Tape × ℚ × Nodes => guided p.1 p.2)
      (encPair tapeEnc pointEnc) checkoutEnc := by
  have p := fst tapeEnc pointEnc
  have a := snd tapeEnc pointEnc
  have v := Keep.inputs_poly.comp p.fst'
  have x := v.fst'.fst'.fst'
  have E := Keep.withExtremes_poly.comp (x.fst'.prod a.snd')
  have U := Flex.channelsOf_time.comp v
  have c := p.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have geo := ((x.fst'.prod v.fst'.fst'.snd').prod E).prod x.snd'.fst'
  exact ((geo.prod U).prod (c.prod p.snd')).prod (Flex.assemble_poly.comp v)

theorem purchases_poly {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (purchases solve) (encPair tapeEnc (encList pointEnc)) (encList linkedEnc) :=
  mapWith ((linked_time h).comp guided_poly) (fst tapeEnc (encList pointEnc))
    (snd tapeEnc (encList pointEnc))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.purchases_poly
