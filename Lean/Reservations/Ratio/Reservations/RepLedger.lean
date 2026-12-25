import Reservations.SlotLedger

/-!
# All four-slot inequalities for one simultaneous ledger

The parent entry on a double uses precisely the same coins and padding
symbol as its own test. The lower labels may be paid above their floors.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j i k : J}
  {x : Mask A} {s : J → Bool} {a : Fin 3} {F : D.Family} {b c : Bool}

theorem Profile.invoice (p : D.Profile j) (x : Mask A) (s : J → Bool)
    (a : Fin 3) (F : D.Family) (r : Bool) :
    p.ledger F x s a (p.zero ^^ r) =
      fullValue (state (p.addr x s)) (rightBit (p.addr x s)) r (p.item x s)
        (p.first F x s a) (p.next F x s a) := by
  rw [ledger,show (p.zero ^^ (p.zero ^^ r)) = r by cases p.zero <;> cases r <;> rfl]

theorem Doubled.lower_payment (p : D.Doubled j) (q : D.Profile p.i) {r : Bool}
    (act : x (D.mark j) = 0) (orient : (q.zero ^^ r) = b)
    (hf : F p.i = q)
    (paid : p.Paid q x s (initialSymbol p q x s a) (q.first F x s a)
      (q.next F x s a) r k c)
    (same : D.preferred x s (D.value p.i b) = D.preferred x s (D.value k c)) :
    let z := Profile.double p
    unit ≤ z.ledger F x s a true + z.ledger F x s a false +
      (F p.i).ledger F x s a b + (F k).ledger F x s a c := by
  subst b
  intro z
  rw [z.ledger_sum F x s a act,hf,q.invoice]
  have first : z.first F x s a = initialSymbol p q x s a := by
    change initialSymbol p (F p.i) _ _ _ = _
    rw [hf]
  have next : z.next F x s a = q.first F x s a := by
    change (F p.i).first _ _ _ _ = _
    rw [hf]
  rw [first,next]
  exact (paid same).trans (add_le_add le_rfl ((F k).ledger_bounds F x s a c).1)

theorem Profile.rep_pair (p : D.Profile j) (F : D.Family) (hh : D.Distinct)
    (rest : D.ChildRestriction) (x : Mask A) (s : J → Bool) (a : Fin 3)
    (act : x (D.mark j) = 0) (hk : D.ht k < D.ht i)
    (eq : D.mark j = D.value i b+D.value k c)
    (same : D.preferred x s (D.value i b) = D.preferred x s (D.value k c)) :
    unit ≤ p.ledger F x s a true + p.ledger F x s a false +
      (F i).ledger F x s a b + (F k).ledger F x s a c := by
  cases p with
  | empty h => exact (h ⟨i,k,b,c,hk,eq⟩).elim
  | single h =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := D.one_unique hh h.single hk h.earlier
      eq (h.pair.trans (add_comm _ _))
    let z := Profile.single h
    rw [Profile.ledger_sum _ F x s a act,add_right_comm _ ((F h.k).ledger _ _ _ _ _)]
    have hp := h.payment hh x s act same.symm (z.first F x s a) (z.next F x s a)
    exact hp.trans (add_le_add (add_le_add le_rfl ((F h.i).ledger_bounds F x s a h.b).1)
      ((F h.k).ledger_bounds F x s a h.c).1)
  | double h =>
    have ht := D.inj (D.unique_top (D.repr_top _ _ hk eq) (D.repr_top _ _ h.lt h.left))
    subst i
    let q := F h.i
    obtain ⟨r,hr,hl,ht⟩ := h.pay_both q hh rest x s act a (q.first F x s a) (q.next F x s a)
    by_cases e : b = h.d
    · subst b
      obtain ⟨ek,ec⟩ := D.slot_unique hh (add_left_cancel (eq.symm.trans h.left))
      subst k c
      exact h.lower_payment q act hr rfl hl same
    · have he : b = !h.d := by cases b <;> cases h0 : h.d <;> simp_all
      subst b
      obtain ⟨ek,ec⟩ := D.slot_unique hh (add_left_cancel (eq.symm.trans h.right))
      subst k c
      have he : (q.zero ^^ (!r)) = !h.d := by rw [← hr]; cases q.zero <;> cases r <;> rfl
      exact h.lower_payment q act he rfl ht same

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Profile.rep_pair
