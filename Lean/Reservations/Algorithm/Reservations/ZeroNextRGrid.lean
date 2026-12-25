import Reservations.ZeroNextREvent
/-! # §13. Price grid for a singleton at either slot in the low panel -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

def grid (up : Bool) (z : Bits) (v u : F) (t : Signs) : ℕ :=
  if up then
    if u = 0 ∧ v = 0 ∧ t 2 = true ∧ both (z 0) (z 1) (z 2) (z 3) (t 0) (t 1) (t 3) then 1 else 0
  else
    if z 2 = 0 ∧ z 3 = 0 ∧ t 3 = true ∧ both (z 0) (z 1) u v (t 0) (t 1) (t 2) then 1 else 0

def charge : LowerOne.Form → Bool → ℕ
  | .free => fun _ => 896
  | .d0101 => fun _ => 1024
  | .d0110 => fun up => if up then 1152 else 1024
  | .d0111 => fun up => if up then 768 else 1024
  | .d1001 => fun _ => 1152
  | .d1011 => fun up => if up then 896 else 1152
  | .d1101 => fun _ => 768
  | .d1111 => fun up => if up then 1024 else 768

def depCount (r : LowerOne.Form) (up : Bool) :=
  let w := r.bits
  32 * ∑ y : Option (Fin 4) → F, ∑ t : Signs, grid up (y ∘ some)
    (lin (w 0) (w 1) (w 2) (w 3) (y ∘ some)) (y none) t

def freeCount (up : Bool) :=
  16 * ∑ y : Option (Option (Fin 4)) → F, ∑ t : Signs, grid up (fun i => y (some (some i)))
    (y (some none)) (y none) t

set_option maxHeartbeats 35000000 in
theorem dep (r : LowerOne.Form) (up : Bool) (ne : r ≠ .free) :
    depCount r up = charge r up := by
  cases r <;> cases up <;> first | contradiction | decide +kernel

set_option maxHeartbeats 18000000 in
theorem free (up : Bool) : freeCount up = charge .free up := by
  cases up <;> decide +kernel

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.dep
