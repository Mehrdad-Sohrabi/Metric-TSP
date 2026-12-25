import Reservations.PurchasePanels

/-!
# A single consistent pricing of all slots

One common padding symbol suffices. A child reads the first symbol of
the actual parent as its second symbol. An entry with no real first
symbol is independent of its history, so arbitrary common padding
leaves the computed conditional means unchanged.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 900000

theorem active_full {i : ℕ} (hi : i ≠ 0) (n r : Bool) (c : Cell) (a b : Fin 3) :
    fullValue i n r c a b = debit c n r a b := by
  have eq : ownLabel i n r ≠ 2 := by
    unfold ownLabel
    simp only [beq_iff_eq,hi,ite_false]
    split_ifs <;> decide
  rw [fullValue,ite_eq_right eq]
  cases n <;> cases r <;> simp [parentValue,hi,debit,Cell.neg,Cell.pos]

theorem full_bounds {L i : ℕ} {n : Bool} {c : Cell}
    (ok : validCell L i n c = true) (r : Bool) (a b : Fin 3) :
    fundedFloor (ownLabel i n r) ≤ fullValue i n r c a b ∧ fullValue i n r c a b ≤ cap := by
  by_cases hi : i = 0
  · subst i
    simp [validCell] at ok
    have he : c.history = [] := ok.2.2
    have ht : 4*d ≤ c.left := ok.2.1.1.1
    have hu : c.left ≤ cap := ok.2.1.1.2
    cases n <;> cases r <;>
      simp [ownLabel,fullValue,parentValue,he,bump,fundedFloor,floorOf,ht,hu]
  · rw [active_full hi]
    have h : fundedFloor (ownLabel i n r) = -d := by
      simp only [ownLabel,beq_iff_eq,hi,ite_false]
      split_ifs <;> decide
    rw [h]
    exact debit_bounds (active_check ok hi) a b r

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

abbrev Family (D : System I J A) := ∀ j, D.Profile j

def Profile.first (p : D.Profile j) (F : D.Family) (x : Mask A) (s : J → Bool) (a : Fin 3) :=
  match p with
  | .double h => Doubled.initialSymbol h (F h.i) x s a
  | _ => a

def Profile.next (p : D.Profile j) (F : D.Family) (x : Mask A) (s : J → Bool) (a : Fin 3) :=
  match p with
  | .double h => (F h.i).first F x s a
  | _ => a

def Profile.ledger (p : D.Profile j) (F : D.Family) (x : Mask A)
    (s : J → Bool) (a : Fin 3) (b : Bool) : Int :=
  fullValue (state (p.addr x s)) (rightBit (p.addr x s)) (p.zero ^^ b) (p.item x s)
    (p.first F x s a) (p.next F x s a)

theorem Profile.valid (p : D.Profile j) (x : Mask A) (s : J → Bool) :
    validCell (number p.code) (state (p.addr x s)) (rightBit (p.addr x s))
      (p.item x s) = true := (p.transition x s).2.1

theorem Profile.ledger_bounds (p : D.Profile j) (F : D.Family) (x : Mask A)
    (s : J → Bool) (a : Fin 3) (b : Bool) :
    fundedFloor (D.symbol x s j b) ≤ p.ledger F x s a b ∧
      p.ledger F x s a b ≤ Signed.Table.cap := by
  have h := full_bounds (p.valid x s) (p.zero ^^ b) (p.first F x s a) (p.next F x s a)
  rw [p.label,show (p.zero ^^ (p.zero ^^ b)) = b by cases p.zero <;> cases b <;> rfl] at h
  exact h

theorem Profile.state_ne (p : D.Profile j) {x : Mask A} (s : J → Bool)
    (h : x (D.mark j) = 0) : state (p.addr x s) ≠ 0 := by
  rw [p.addr_val]
  simp [state,h]
  split <;> decide

theorem Profile.ledger_sum (p : D.Profile j) (F : D.Family) (x : Mask A)
    (s : J → Bool) (a : Fin 3) (h : x (D.mark j) = 0) :
    p.ledger F x s a true + p.ledger F x s a false =
      Selection.debit (p.item x s) (rightBit (p.addr x s)) false (p.first F x s a) (p.next F x s a) +
      Selection.debit (p.item x s) (rightBit (p.addr x s)) true (p.first F x s a) (p.next F x s a) := by
  simp only [ledger,active_full (p.state_ne s h)]
  cases p.zero <;> first | rfl | exact add_comm _ _

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.Profile.ledger_bounds
#print axioms Reservations.Selection.System.Profile.ledger_sum
