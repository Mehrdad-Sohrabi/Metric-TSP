import CloudSideMachine
import PaperDecision
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Connecting the polynomial small-cut search to the split flags
-/
namespace Reservations.Paper.SmallCut
open Turing Turing.MultiTapeTM MetricTSP ShiftMachine TSPGap
set_option maxHeartbeats 1400000

theorem members_decode (n : ℕ) (D : Node) : members n D = decode n D := by
  ext i
  rw [mem_members,mem_decode]

theorem coversSides {n : ℕ} (D : Node) (xs : List ℚ) {r : Fin n}
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (hr : r ∉ decode n D)
    (hD : cutSum (edgeVec n xs) (decode n D) ≤ 4) :
    CoversSides (edgeVec n xs) (decode n D) r (smallSides n r.val D xs) := by
  rw [← members_decode] at hr hD ⊢
  intro I hI
  obtain ⟨L,hL,hmem⟩ := smallSides_covers D xs (Near.feasible_gap hx) hr hD I hI
  exact ⟨L,hL,(members_decode n L).symm.trans hmem⟩

theorem side_machine :
    Machine (encPair (encPair encUnary encNat) (encPair natEncoding vectorEncoding)) toursEncoding
      (fun p : (ℕ × ℕ) × Node × List ℚ => smallSides p.1.1 p.1.2 p.2.1 p.2.2) :=
  compile smallSides_poly

end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.side_machine
#print axioms Reservations.Paper.SmallCut.coversSides
