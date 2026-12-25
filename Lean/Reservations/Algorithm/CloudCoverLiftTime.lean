import CloudCoverLift
import CloudCoverLayersTime
import CloudCoverZeroTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Composing the retained-family compiler and the geometric solver. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

open Flex

abbrev ordersEnc := encPair (encList wireEnc) addrEnc
abbrev familyInputEnc := encPair edgeInputCode (encPair ordersEnc ratListEnc)
abbrev freeInputEnc := encPair mstCode rowsOfSides

def addFree (p : (MatrixInput × Edges) × Sides) : Sides := p.2 ++ freeEdges p.1.1 p.1.2

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList layers
  freeEdges cover expand

theorem addFree_time : ComputableInPolyTime addFree freeInputEnc rowsOfSides :=
  (listAppend sidesCode).comp
    ((snd mstCode rowsOfSides).prod (freeEdges_time.comp (fst mstCode rowsOfSides)))

theorem retainedSolve_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (retainedSolve solve) familyInputEnc ratListEnc := by
  have hl := layers_time.comp (fst edgeInputCode (encPair ordersEnc ratListEnc))
  have hq := snd edgeInputCode (encPair ordersEnc ratListEnc)
  unfold retainedSolve preparedPlan
  exact (cover_time h).comp ((hl.prod hq.fst').prod hq.snd')

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.retainedSolve_time
