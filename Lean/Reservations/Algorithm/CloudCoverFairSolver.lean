import CloudCoverFairTrialTime
import CloudCoverFairTrial
import JoinRepair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The exact binary rational join solver on the subdivided graph.
The price matrix supplied here need only be nonnegative. -/
namespace Reservations.Paper.SignedJoin
open Finset TSPGap DirectedLP Turing Turing.MultiTapeTM ComputableInPolyTime Flex
open RecursiveTSP.Pricing hiding Edges
set_option maxHeartbeats 1650000
set_option maxRecDepth 8600

def exactSolver (p : SimpleInput) : Edges := Join.rational (p.1,Price.oddList p.1.1 p.2)

theorem solver_poly : ComputableInPolyTime exactSolver simpleEnc linksCode := by
  have a := fst pricesEnc linksCode
  have h := Price.oddList_poly.comp (a.fst'.prod (snd pricesEnc linksCode))
  exact Join.rational_poly.comp (((unary_to_binary.comp a.fst').prod a.snd').prod h)

theorem solver_exact : Solves exactSolver := by
  intro n c D L nn good listed
  have ho := even_oddSet D.val good
  obtain ⟨J,hJ⟩ := Join.rational_spec nn (Price.oddList_spec listed) ho
  have eq : oddVerts D = oddSet D.val := by
    ext v
    simp only [oddVerts,oddSet,mem_filter,mem_univ,true_and]
    have he : degreeIn D v = mdeg D.val v := by
      unfold degreeIn mdeg
      congr 1
    rw [he]
  refine ⟨J,⟨?_,?_⟩,hJ.repr⟩
  · rw [eq]; exact Price.pricing_join hJ.join
  intro H off hit
  rw [eq] at hit
  exact hJ.minimal H (Christofides.join_conversion off hit)

end Reservations.Paper.SignedJoin
#print axioms Reservations.Paper.SignedJoin.solver_poly
#print axioms Reservations.Paper.SignedJoin.solver_exact
