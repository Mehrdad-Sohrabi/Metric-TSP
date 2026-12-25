import Reservations.KeyLinks

/-!
# Why a child's positive rebate cannot underpay a grandchild

If the upper B slot is reduced on the 55 panel, every selected lower
label has bit zero. A grandchild with zero mark bit must then use the
parent's C state, where this positive reduction is absent.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

theorem Profile.number_double (p : D.Profile j) :
    300 ≤ number p.code ↔ D.Double j := by
  cases p with
  | empty h =>
    have hn : ¬ D.Double j := fun e => h (D.double_repr j e)
    simp [Profile.code,number,hn]
  | single h => simp only [Profile.code,h.single]; split <;> decide
  | double h => exact ⟨fun _ => h.double,fun _ => h.bounds.1⟩

theorem symbol_zero {x : Mask A} {s : J → Bool} {i : J} {b : Bool}
    (h : D.symbol x s i b = 5 ∨ D.symbol x s i b = 6) :
    x (D.value i b) = 0 := by
  have he : Signed.Table.bit (D.symbol x s i b) = decide (x (D.value i b) = 1) := digit_bit _ _ _
  rcases binary (x (D.value i b)) with e|e
  · exact e
  rw [e] at he
  rcases h with h|h <;> rw [h] at he <;> contradiction

theorem Doubled.grandchild (p : D.Doubled j) (q : D.Doubled p.i) (hh : D.Distinct)
    (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0)
    (key : Ckey ((Profile.double q).item x s).key)
    (ha : x (D.mark p.i) = 0) (b : Bool) : x (D.value p.i b) = 0 := by
  have h := (q.C_lower x s key).2.2
  obtain ⟨e,hb⟩ := p.align q hh
  rw [active_bit b p.d ha,(p.child_bits x act).1,e]
  rcases hb with h'|h'
  · rw [h'.1]; exact symbol_zero h.1
  · rw [h'.1]; exact symbol_zero h.2

variable [Fintype J] {x : Mask A} {s : J → Bool}

theorem Doubled.no_loss (p : D.Doubled j) (Z : D.Family) (v : Statements Z)
    (hh : D.Distinct) (act : x (D.mark j) = 0) (hd : D.Double p.i) (b : Bool) :
    0 ≤ spread Z v p.i b x s := by
  have hc (a : Settlement (Z p.i)) : x (D.mark p.i) = 0 → 0 ≤ a.cost b x s := by
    intro ha
    have lo := ((Z p.i).number_double).mpr hd
    cases a with
    | zero t => have he := t.layout; omega
    | single t => have he := t.layout; omega
    | plain _ _ => exact le_rfl
    | child t =>
      have e : Ckey ((Z p.i).item x s).key → x (D.value p.i b) = 0 := by
        cases eq : Z p.i with
        | empty no => exact (no (D.double_repr _ hd)).elim
        | single q => exact (q.single hd).elim
        | double q => exact fun h => p.grandchild q hh x s act h ha b
      have pay := t.costRange x s
      have save := t.savingRange x s
      by_cases he : x (D.value p.i b) = 0
      · by_cases hb : s p.i = b <;>
          simp [Settlement.cost,Settlement.inc,ChildSources.shift,he,hb] <;> linarith
      · have hn : ¬ Ckey ((Z p.i).item x s).key := fun k => he (e k)
        simp [Ckey] at hn
        simp [Profile.jointC,Profile.event,ind,hn.1,hn.2] at save
        by_cases hb : s p.i = b <;>
          simp [Settlement.cost,Settlement.inc,ChildSources.shift,he,hb] <;> linarith
  unfold spread firm
  by_cases ha : x (D.mark p.i) = 0
  · rw [active_settled _ _ _ _ _ _ ha]
    linarith only [hc (v p.i) ha,payment_ge Z 0 p.i b x s]
  · rw [inactive_settled _ _ _ _ _ _ ha]
    exact sub_nonneg.mpr (payment_ge _ _ _ _ _ _)

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Doubled.no_loss
