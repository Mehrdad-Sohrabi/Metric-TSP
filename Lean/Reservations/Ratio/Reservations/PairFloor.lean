import Reservations.ActualShift

/-!
# Minimum lower contributions in the four-slot inequalities

The parent entry on a double uses precisely the same coins and padding
symbol as its own test. Only a double needs the upper parent entry above its floor.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j i k : J}
  {x : Mask A} {s : J → Bool} {a : Fin 3} {F : D.Family} {b c : Bool}

theorem Doubled.lower_floor (p : D.Doubled j) (q : D.Profile p.i) {r : Bool}
    (act : x (D.mark j) = 0) (orient : (q.zero ^^ r) = b)
    (hf : F p.i = q)
    (paid : p.Paid q x s (initialSymbol p q x s a) (q.first F x s a)
      (q.next F x s a) r k c)
    (same : D.preferred x s (D.value p.i b) = D.preferred x s (D.value k c)) :
    let z := Profile.double p
    unit ≤ z.ledger F x s a true + z.ledger F x s a false +
      (F p.i).ledger F x s a b + fundedFloor (D.symbol x s k c) := by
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
  exact paid same

theorem Profile.rep_floor (p : D.Profile j) (F : D.Family) (hh : D.Distinct)
    (rest : D.ChildRestriction) (x : Mask A) (s : J → Bool) (a : Fin 3)
    (act : x (D.mark j) = 0) (hk : D.ht k < D.ht i)
    (eq : D.mark j = D.value i b+D.value k c)
    (same : D.preferred x s (D.value i b) = D.preferred x s (D.value k c)) :
    unit ≤ p.ledger F x s a true + p.ledger F x s a false +
      (if D.Double j then (F i).ledger F x s a b else fundedFloor (D.symbol x s i b)) + fundedFloor (D.symbol x s k c) := by
  cases p with
  | empty h => exact (h ⟨i,k,b,c,hk,eq⟩).elim
  | single h =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := D.one_unique hh h.single hk h.earlier
      eq (h.pair.trans (add_comm _ _))
    let z := Profile.single h
    rw [ite_eq_right h.single,Profile.ledger_sum _ F x s a act,add_right_comm _ (fundedFloor (D.symbol x s h.k h.c))]
    have hp := h.payment hh x s act same.symm (z.first F x s a) (z.next F x s a)
    exact hp
  | double h =>
    rw [ite_eq_left h.double]
    have ht := D.inj (D.unique_top (D.repr_top _ _ hk eq) (D.repr_top _ _ h.lt h.left))
    subst i
    let q := F h.i
    obtain ⟨r,hr,hl,ht⟩ := h.pay_both q hh rest x s act a (q.first F x s a) (q.next F x s a)
    by_cases e : b = h.d
    · subst b
      obtain ⟨ek,ec⟩ := D.slot_unique hh (add_left_cancel (eq.symm.trans h.left))
      subst k c
      exact h.lower_floor q act hr rfl hl same
    · have he : b = !h.d := by cases b <;> cases h0 : h.d <;> simp_all
      subst b
      obtain ⟨ek,ec⟩ := D.slot_unique hh (add_left_cancel (eq.symm.trans h.right))
      subst k c
      have he : (q.zero ^^ (!r)) = !h.d := by rw [← hr]; cases q.zero <;> cases r <;> rfl
      exact h.lower_floor q act he rfl ht same

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Profile.rep_floor
