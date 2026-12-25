import Reservations.ZeroNextMenuCount
import Reservations.QSingleRated

/-!
# §13. Single unpaired lower rows, the eight local forms

Coordinates for a dependent upper mark are in the ordered basis
(a, mark a, c, mark c). The all-zero word labels an independent
extra coordinate, never a zero mark.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {q : D.SinglePair j} {B : RowPair D (row q)}
    (reg : D.Regular) (hh : D.Distinct)

inductive Form where
  | free | d0101 | d0110 | d0111 | d1001 | d1011 | d1101 | d1111
  deriving DecidableEq

namespace Form
def bits : Form → Bits
  | .free => ![0,0,0,0]
  | .d0101 => ![0,1,0,1]
  | .d0110 => ![0,1,1,0]
  | .d0111 => ![0,1,1,1]
  | .d1001 => ![1,0,0,1]
  | .d1011 => ![1,0,1,1]
  | .d1101 => ![1,1,0,1]
  | .d1111 => ![1,1,1,1]

def cap : Form → Bool → ℕ
  | .free | .d0110 => fun o => if o then 1600 else 640
  | .d0101 => fun o => if o then 1280 else 256
  | .d0111 | .d1111 => fun o => if o then 1536 else 640
  | .d1001 => fun o => if o then 1280 else 512
  | .d1011 => fun o => if o then 1536 else 384
  | .d1101 => fun o => if o then 1792 else 768

def block : Form → Bool
  | .d0101 | .d1011 => true
  | _ => false

def coin (r : Form) := decide (r = .d1001)

def charge (r : Form) := QSingle.tariff (r.bits 0) (r.bits 1) (r.bits 2) (r.bits 3)

def fits (B : RowPair D (row q)) (r : Form) : Prop :=
  if r = .free then D.Fresh (adjoin (D.mark B.u) (OneLow.basis B))
  else D.mark B.u = combination (OneLow.basis B) r.bits

def bound (r : Form) (o : Bool) :=
  let w := r.bits
  32 * ∑ z : Bits, ∑ t, countEvent o r.block z (lin (w 0) (w 1) (w 2) (w 3) z) t

def freeCount (o : Bool) :=
  16 * ∑ z : Option (Fin 4) → F, ∑ t, countEvent o false (z ∘ some) (z none) t

set_option maxHeartbeats 11000000 in
theorem bounds (r : Form) (o : Bool) (dep : r ≠ .free) :
    r.bound o ≤ r.cap o := by
  cases r <;> cases o <;> first | contradiction | decide +kernel

set_option maxHeartbeats 4600000 in
theorem bounds_free (o : Bool) : freeCount o ≤ free.cap o := by
  cases o <;> decide +kernel

theorem unique_coin (r : Form) (h : r.bits = d1001.bits) : r = d1001 := by
  cases r <;> first | rfl | exact absurd h (by decide +kernel)
end Form

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Form.bounds
