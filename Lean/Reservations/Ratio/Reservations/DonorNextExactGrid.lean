import Reservations.DonorNextExactSelection

/-! # §13. The active-upper, inactive-lower part of a high Q incidence -/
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
open LocalBits OneHigh SharedBits PartnerCharge
variable {R : Type} {x : Mask A} {s : J → Bool}
    (B : RowPair D (row p))
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (hi : high p) (once : ¬twice D (row p))

def segment (Z : D.Family) (p : D.SinglePair j) (k i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0

def cell (z : Bits) (v : F) (s : Signs) : ℕ :=
  if z 0 = z 2 ∧ v ≠ 0 ∧ s 0 = true ∧ s 1 = true ∧
      strictCover (z 0) (z 1) (z 3) (s 2) (s 3) = true then 1 else 0

def amount (w : Bits) :=
  16 * ∑ z : Bits, ∑ s : Signs, cell z (lin (w 0) (w 1) (w 2) (w 3) z) s

theorem physical_charge (f : Form) : 1024 + amount f.bits ≤ f.charge := by
  cases f <;> decide +kernel

set_option maxHeartbeats 8500000 in
theorem worst : ∀ w : Bits, 1024 + amount w ≤ Form.free.charge := by decide +kernel

def lifted := 8 * ∑ z : Option (Fin 4) → F, ∑ s : Signs, cell (z ∘ some) (z none) s

theorem lifted_ok : 1024 + lifted ≤ Form.free.charge := by decide +kernel

include reg hh adj hp hq eq e once
theorem detected (hit : segment Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value p.i p.b) = 0 ∧
    cell (observe (OneHigh.rows B) x) (x (D.mark p.i)) (QSingle.orientation B i b s) = 1 := by
  have E := edge reg hh adj p q e
  have opp := E.flip.p_ne hh eq
  have m := E.flip.owner hh eq
  rw [eq] at m
  have event := hit.1
  have z : x (row p) = 0 := by rw [m];exact event.1.1.2.1.2.2.2.1
  have same : x (D.value B.u B.a) = x (D.value B.t B.b) := by
    have zz := z
    rw [B.eq,map_add] at zz
    exact add_right_cancel (zz.trans (double_zero _).symm)
  obtain ⟨t,cov⟩ := CompleteIncidence.active_forces reg hh adj hp hq eq opp event.1.1 event.2 hit.2
  have pos := CompleteIncidence.positive reg hh adj hq eq opp p event.1.1 event.2
  have top := event.1.1.2.1.1
  rw [p.pair,map_add,t,zero_add] at top
  refine ⟨top,event.1.1.2.1.2.2.2.2.1,t,?_⟩
  unfold cell
  apply ite_eq_left
  exact ⟨same,hit.2,decide_eq_true pos.2.2,decide_eq_true event.1.1.2.1.2.2.2.2.2,
    CompleteIncidence.seen B once m z hh cov⟩
end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.worst
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.detected
