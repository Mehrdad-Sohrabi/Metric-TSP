import Reservations.ChildBudget

/-!
# A double panel and the key of its type-one parent

The two exceptional unordered panels automatically have an active
child. Their indicators are unchanged by swapping the parent coin.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  {j : J} (p : D.Doubled j) (x : Mask A) (s : J → Bool)

theorem Profile.jointB_ind (z : D.Profile j) :
    z.jointB x s = ind (Bkey (z.item x s).key) := by
  by_cases e : (z.item x s).key = 3343 <;> simp [Bkey,jointB,event,ind,e]

theorem Profile.jointC_ind (z : D.Profile j) :
    z.jointC x s = ind (Ckey (z.item x s).key) := by
  by_cases e : (z.item x s).key = 5565 <;> simp [Ckey,jointC,event,ind,e]

namespace Doubled

theorem B_active (h : Bkey ((Profile.double p).item x s).key) :
    x (D.mark j) = 0 := by
  have a : D.symbol x s p.i p.d ≤ 6 := (digit_range _ _ _).2
  have b : D.symbol x s p.i (!p.d) ≤ 6 := (digit_range _ _ _).2
  have c : D.symbol x s p.k p.b ≤ 6 := (digit_range _ _ _).2
  have d : D.symbol x s p.l p.c ≤ 6 := (digit_range _ _ _).2
  have h₁ := (p.B_lower x s h).1
  rw [Bkey,p.labels] at h
  have hb : D.symbol x s p.i p.d = 3 ∨ D.symbol x s p.i p.d = 4 := by omega
  have ht : x (D.value p.i p.d) = 1 := by
    have he : Signed.Table.bit (D.symbol x s p.i p.d) =
        decide (x (D.value p.i p.d) = 1) := digit_bit _ _ _
    apply of_decide_eq_true
    rw [← he]
    rcases hb with h|h <;> rw [h] <;> decide
  rw [p.left,map_add,ht,((digit_three _ _ _).mp h₁).1,double_zero]

theorem C_active (h : Ckey ((Profile.double p).item x s).key) :
    x (D.mark j) = 0 := by
  have t := p.C_lower x s h
  rw [p.left,map_add,symbol_zero t.2.2.1,((digit_five _ _ _).mp t.1).1,zero_add]

theorem parent_coin (q : D.SinglePair p.i) (hh : D.Distinct) :
    ((Profile.single q).item x (flip p.i s)).key = ((Profile.single q).item x s).key := by
  have hn : p.k ≠ p.i := fun e => p.lt.ne (congrArg D.ht e)
  have hm : p.l ≠ p.i := fun e => p.lt'.ne (congrArg D.ht e)
  rw [p.lower_pair _ _ q hh,p.lower_pair _ _ q hh]
  simp [System.symbol,flip,hn,hm]

theorem B_parent (q : D.SinglePair p.i) (hh : D.Distinct) :
    Bkey ((Profile.double p).item x s).key ↔
      x (D.mark j) = 0 ∧ ((Profile.single q).item x s).key = 33 := by
  constructor
  · intro h
    have hm := p.B_active x s h
    exact ⟨hm,(p.B_equiv x s q hh hm).mp h⟩
  · exact fun h => (p.B_equiv x s q hh h.1).mpr h.2

theorem C_parent (q : D.SinglePair p.i) (hh : D.Distinct) :
    Ckey ((Profile.double p).item x s).key ↔
      x (D.mark j) = 0 ∧ ((Profile.single q).item x s).key = 55 := by
  constructor
  · intro h
    have hm := p.C_active x s h
    exact ⟨hm,(p.C_equiv x s q hh hm).mp h⟩
  · exact fun h => (p.C_equiv x s q hh h.1).mpr h.2

theorem B_flip (q : D.SinglePair p.i) (hh : D.Distinct) :
    Bkey ((Profile.double p).item x (flip p.i s)).key ↔ Bkey ((Profile.double p).item x s).key := by
  rw [p.B_parent _ _ q hh,p.B_parent _ _ q hh,p.parent_coin x s q hh]

theorem C_flip (q : D.SinglePair p.i) (hh : D.Distinct) :
    Ckey ((Profile.double p).item x (flip p.i s)).key ↔ Ckey ((Profile.double p).item x s).key := by
  rw [p.C_parent _ _ q hh,p.C_parent _ _ q hh,p.parent_coin x s q hh]

end Doubled
end Reservations.Selection.System
#print axioms Reservations.Selection.System.Doubled.B_flip
#print axioms Reservations.Selection.System.Doubled.C_flip
