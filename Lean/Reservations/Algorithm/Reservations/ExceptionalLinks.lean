import Reservations.Grandchild

/-!
# Signs at the two type-one exceptions

On an active child, each exceptional key determines the state of the
parent and forces the relevant parent slot to be negative whenever
the representation requires payment.
-/
noncomputable section
namespace Reservations.Selection.System.Doubled
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1100000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  {j k : J} (p : D.Doubled j) {b c : Bool} {x : Mask A} {s : J → Bool}

theorem any_lower (hh : D.Distinct) (eq : D.mark j = D.value p.i b+D.value k c) :
    (b = p.d ∧ k = p.k ∧ c = p.b) ∨ (b = !p.d ∧ k = p.l ∧ c = p.c) := by
  by_cases h : b = p.d
  · subst b
    exact .inl ⟨rfl,D.slot_unique hh (add_left_cancel (eq.symm.trans p.left))⟩
  have he : b = !p.d := by cases b <;> cases h0 : p.d <;> simp_all
  subst b
  exact .inr ⟨rfl,D.slot_unique hh (add_left_cancel (eq.symm.trans p.right))⟩

theorem paid_exception (hh : D.Distinct) (act : x (D.mark j) = 0)
    (eq : D.mark j = D.value p.i b+D.value k c)
    (same : D.preferred x s (D.value p.i b) = D.preferred x s (D.value k c))
    {t : F} (hk : x (D.value p.k p.b) = t ∧ x (D.mark p.k) = 0 ∧ decide (s p.k = p.b) = false)
    (hl : x (D.value p.l p.c) = t ∧ x (D.mark p.l) = 0 ∧ decide (s p.l = p.c) = false) :
    x (D.mark p.i) = 0 ∧ x (D.value p.i b) = t ∧ s p.i ≠ b := by
  obtain ⟨hm,hv⟩ := p.parent_state x act hk.1 hl.1
  refine ⟨hm,hv b,?_⟩
  intro he
  have hp := (D.prefer_slot hh x s p.i b).mpr (Or.inr he)
  have hn := (D.prefer_slot hh x s k c).mp (same.symm.trans hp)
  rcases p.any_lower hh eq with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · simp [hk.2.1] at hn
    simp [hn] at hk
  · simp [hl.2.1] at hn
    simp [hn] at hl

theorem paid_C (hh : D.Distinct) (act : x (D.mark j) = 0)
    (eq : D.mark j = D.value p.i b+D.value k c)
    (same : D.preferred x s (D.value p.i b) = D.preferred x s (D.value k c))
    (h : Ckey ((Profile.double p).item x s).key) :
    x (D.mark p.i) = 0 ∧ x (D.value p.i b) = 0 ∧ s p.i ≠ b := by
  obtain ⟨ha,hb,_⟩ := p.C_lower x s h
  exact p.paid_exception hh act eq same ((digit_five _ _ _).mp ha) ((digit_five _ _ _).mp hb)

theorem paid_B (hh : D.Distinct) (act : x (D.mark j) = 0)
    (eq : D.mark j = D.value p.i b+D.value k c)
    (same : D.preferred x s (D.value p.i b) = D.preferred x s (D.value k c))
    (h : Bkey ((Profile.double p).item x s).key) :
    x (D.mark p.i) = 0 ∧ x (D.value p.i b) = 1 ∧ s p.i ≠ b := by
  obtain ⟨ha,hb⟩ := p.B_lower x s h
  exact p.paid_exception hh act eq same ((digit_three _ _ _).mp ha) ((digit_three _ _ _).mp hb)

end Reservations.Selection.System.Doubled
#print axioms Reservations.Selection.System.Doubled.paid_C
#print axioms Reservations.Selection.System.Doubled.paid_B
