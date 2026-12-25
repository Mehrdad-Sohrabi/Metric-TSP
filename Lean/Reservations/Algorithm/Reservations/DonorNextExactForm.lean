import Reservations.DonorNextHighMenu
import Reservations.ZeroNextMenuPlus

/-! # §13. High single rows indexed by their physical linear form -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighExact
open LocalBits OneHigh

inductive Form where
  | free | d0101 | d0110 | d0111 | d1001 | d1011 | d1101 | d1110 | d1111
  deriving DecidableEq

def Form.bits : Form → Bits
  | .free => ![0,0,0,0]
  | .d0101 => ![0,1,0,1]
  | .d0110 => ![0,1,1,0]
  | .d0111 => ![0,1,1,1]
  | .d1001 => ![1,0,0,1]
  | .d1011 => ![1,0,1,1]
  | .d1101 => ![1,1,0,1]
  | .d1110 => ![1,1,1,0]
  | .d1111 => ![1,1,1,1]

def Form.cap : Form → Bool → ℕ
  | .free | .d0110 | .d1001 => fun o => if o then 1600 else 640
  | .d0101 => fun o => if o then 1536 else 512
  | .d0111 | .d1101 => fun o => if o then 1536 else 640
  | .d1011 | .d1110 => fun o => if o then 1856 else 768
  | .d1111 => fun o => if o then 1792 else 768

def Form.charge : Form → ℕ
  | .d1011 | .d1110 => 1056
  | .free | .d0111 | .d1101 => 1120
  | _ => 1088

def Form.fits (B : RowPair D (row p)) (f : Form) : Prop :=
  if f = .free then D.Fresh (adjoin (D.mark p.i) (OneHigh.rows B))
  else D.mark p.i = combination (OneHigh.rows B) f.bits

def Form.extreme (f : Form) := (f = .d1011 ∨ f = .d1110)

theorem Form.finite_count (f : Form) (h : f ≠ .free) :
    let w := f.bits
    census (w 0) (w 1) (w 2) (w 3) = f.cap true ∧
    (32 * ∑ z : Bits, ∑ s : Signs, tripleHit z (lin (w 0) (w 1) (w 2) (w 3) z) s) = f.cap false := by
  cases f <;> first | contradiction | decide +kernel

theorem free_triple :
    (16 * ∑ z : Option (Fin 4) → F, ∑ s : Signs, tripleHit (z ∘ some) (z none) s) = 640 := by
  decide +kernel

end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.Form.finite_count
