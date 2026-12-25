import CloudCoverSketch
import CloudCoverFrameTime

/-! The input to the solver is a dimension bound, a finite sketch
of the networks, and the rational copy prices. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400


abbrev inputEnc := encPair encUnary (encPair sketchEnc ratListEnc)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem run_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (run solve) inputEnc ratListEnc := by
  have hn := fst encUnary (encPair sketchEnc ratListEnc)
  have hx := snd encUnary (encPair sketchEnc ratListEnc)
  exact (answer_poly h).comp (hn.prod ((build_time.comp hx.fst').prod hx.snd'))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.run_time
