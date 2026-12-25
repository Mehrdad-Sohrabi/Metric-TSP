import Reservations.ZeroNextRAmplified
import Reservations.QDoubleBonus
/-! # §13. Invoices for unique ordinary rows -/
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

def Eligible (p : D.SinglePair j) :=
  D.Represented (row p) ∧ ¬twice D (row p) ∧ ¬paired p ∧ (low p ∨ high p)

def extra (p : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  s p.k ≠ p.c ∨ (x (D.mark p.i) ≠ 0 ∧
    (high p ∨ ∀ B : RowPair D (row p), ∀ r : LowerOne.Form, r.fits B → r.block ≠ true))

def invoice (Z : D.Family) (p : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  preliminary Z p x s ∨ (amplified Z p x s ∧ extra p x s)

def bill (Z : D.Family) (p : D.SinglePair j) :=
  16384 * D.chargeMean j (fun x s => ind (invoice Z p x s))

def taken (Z : D.Family) : Omitted J A := fun j k x s =>
  ∃ (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool),
    Z j = .single p ∧ Z k = .single q ∧ Eligible p ∧ Eligible q ∧ Ordinary p q i ∧
    live Z j k i b x s ∧ Isolated.activeTriple p q.i i q.b b x s ∧ extra p x s

def raised (Z : D.Family) (raw : J → ℕ) (j : J) : ℕ :=
  match Z j with
  | .single p => if Eligible p then ⌈bill Z p⌉₊ else booked Z raw j
  | _ => booked Z raw j

theorem invoice_le (a : invoice Z p x s) : amplified Z p x s :=
  a.elim covered And.left

theorem off {raw : J → ℕ} (hp : Z j = .single p) (no : ¬Eligible p) :
    Isolated.revise Z (raised Z raw) j = Isolated.revise Z (booked Z raw) j := by
  simp only [Isolated.revise,raised,hp,ite_eq_right no]

theorem Eligible.level (a : Eligible p) : D.ht p.i ≤ D.height (D.mark p.k) :=
  a.2.2.2.elim (fun l => l.le) (fun h => le_of_eq h.symm)

theorem on {raw : J → ℕ} (hp : Z j = .single p) (yes : Eligible p) :
    Isolated.revise Z (raised Z raw) j = ⌈bill Z p⌉₊ := by
  rw [Isolated.revise_off _ hp (fun h => yes.level.not_gt h.1)]
  simp only [raised,hp,ite_eq_left yes]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.on
