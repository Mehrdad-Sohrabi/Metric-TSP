import Reservations.TransferCapacity

/-!
# Fixed shares at type zero and forced donors in §13
On a represented path these preliminary shares will be replaced
by the solution of the state-copy flow.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Classical Parity LocalBits
set_option maxHeartbeats 2100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family}

structure FixedShares (Z : D.Family) where
  val : J → J → J → Bool → Bool → Bool → ℝ
  nn : ∀ j k i b C B, 0 ≤ val j k i b C B
  complement : ∀ j k i b C B, val j k i b C B + val k j i b B C = 1
  swing : ∀ j k i b C B B', number (Z j).code = 0 →
    |val j k i b C B - val j k i b C B'| ≤ 2/3

namespace FixedShares
variable (F₀ : FixedShares Z)
def zeroFee (j : J) (C : Bool) : ℝ :=
  ∑ r : J × J × Bool, ∑ B : Bool, mass Z j r.1 r.2.1 r.2.2 / 2 *
    (if StateTable.forced D r.1 then 1 else F₀.val j r.1 r.2.1 r.2.2 C B)

def ZeroPaid : Prop :=
  ∀ j M, D.Top (D.ht M) (D.mark j) → ¬D.Represented (D.mark j) → incident D j →
    ∀ C, 32 * F₀.zeroFee j C ≤ 8 - 8 * tripleRate D j

end FixedShares
end Reservations.Selection.System.Transfer
