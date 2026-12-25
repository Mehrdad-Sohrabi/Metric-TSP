import Reservations.QDoubleCharge
/-!
# §13. Charge the strict-test exceptions against the slack in the owner's count
The separate largest preliminary and exceptional charges need not occur
in the same panel. The four coordinate layouts use the same basis for
both tests.
-/
namespace Reservations.Selection.System.Transfer.QDouble
open Finset Parity LocalBits UpperPanel LowerPanel
set_option maxHeartbeats 45000000
set_option maxRecDepth 28000
def fits (owner extra : ℕ) : Prop :=
  owner ≤ 1760 ∧ (extra ≤ 48 ∨ owner + extra ≤ 1792)

instance (a d : ℕ) : Decidable (fits a d) := by unfold fits; infer_instance

def addAligned (a b : Slot) := 8 * ∑ z : Base, ∑ s : Coins,
    cell z (a.read z) (a.read z + b.read z) s
def addOne (a : Slot) (opp : Bool) := 4 * ∑ z : PanelState, ∑ s : Coins,
    cell (z ∘ some) (a.read (z ∘ some) + if opp then z none else 0) (z none) s
def addMark (m : Mark) := 4 * ∑ z : PanelState, ∑ s : Coins,
    cell (z ∘ some) (z none) (m.read (z ∘ some)) s
def addBoth := 2 * ∑ z : Option (Option (Fin 4)) → F, ∑ s : Coins,
    cell (z ∘ some ∘ some) (z none) (z (some none)) s

theorem match_aligned (a b : Slot) : fits (aligned a b) (addAligned a b) := by
  cases a <;> cases b <;> decide +kernel
theorem match_one (a : Slot) (opp : Bool) : fits (one a opp) (addOne a opp) := by
  cases a <;> cases opp <;> decide +kernel
theorem match_mark (m : Mark) : fits (marked m) (addMark m) := by
  cases m <;> decide +kernel
theorem match_both : fits both addBoth := by decide +kernel

end Reservations.Selection.System.Transfer.QDouble
#print axioms Reservations.Selection.System.Transfer.QDouble.match_aligned
#print axioms Reservations.Selection.System.Transfer.QDouble.match_both
