import CloudCoverFairWorldTime
import CloudCoverFairCombinations
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A fixed support bound is a parameter of the algorithm.
The list of tests and the resulting worlds are both generated
in polynomial time from the actual input rows. -/
namespace Reservations.Paper.Fair
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500

section
attribute [local irreducible] encUnary encNat encList encPair half hit worlds xorBits

theorem combinations_poly (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Rows => combinations p.1 p.2 k) seekEnc nodesCode := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    have q := fst seekEnc nodeCode
    have z := snd seekEnc nodeCode
    have next := mapWith xorBits_poly (q.fst'.prod z) (ih.comp q)
    exact flatMapWith next id' ((cons nodeCode).comp ((const []).prod (snd encUnary nodesCode)))

theorem tests_poly (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Rows => tests p.1 p.2 k) seekEnc nodesCode :=
  (ComputableInPolyTime.filter (bool_not.comp (listIsEmpty' encNat))).comp (combinations_poly k)

theorem sample_poly (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Rows => sample p.1 p.2 k) seekEnc nodesCode :=
  worlds_poly.comp ((fst encUnary nodesCode).prod (tests_poly k))

theorem eval_poly :
    ComputableInPolyTime (fun p : (ℕ × Bits) × Bits => eval p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary nodeCode) nodeCode) encBool := by
  have p := fst (encPair encUnary nodeCode) nodeCode
  have h := filterWith (contains (fst nodeCode encNat) (snd nodeCode encNat))
    p.snd' (binary_range.comp p.fst')
  exact hit_poly.comp ((snd (encPair encUnary nodeCode) nodeCode).prod h)

end
end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.sample_poly
#print axioms Reservations.Paper.Fair.eval_poly
