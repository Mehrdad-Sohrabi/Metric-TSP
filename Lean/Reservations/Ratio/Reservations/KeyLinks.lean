import Reservations.PurchasedAllocation

/-!
# Recovering the exceptional parent conditions from the lower labels
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 950000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

def Bkey (k : ℕ) := k = 3343 ∨ k = 4333
def Ckey (k : ℕ) := k = 5565 ∨ k = 6555

theorem digit_three : ∀ a h : F, ∀ s : Bool,
    digit a h s = 3 ↔ a = 1 ∧ h = 0 ∧ s = false := by decide

theorem digit_five : ∀ a h : F, ∀ s : Bool,
    digit a h s = 5 ↔ a = 0 ∧ h = 0 ∧ s = false := by decide

namespace Doubled
variable (p : D.Doubled j) (x : Mask A) (s : J → Bool)

theorem labels :
    ((Profile.double p).item x s).key =
    1000*D.symbol x s p.i p.d+100*D.symbol x s p.k p.b+
      10*D.symbol x s p.i (!p.d)+D.symbol x s p.l p.c :=
  ((Profile.double p).transition x s).1

theorem lower_pair (q : D.SinglePair p.i) (hh : D.Distinct) :
    ((Profile.single q).item x s).key =
      10*D.symbol x s p.k p.b+D.symbol x s p.l p.c := by
  have lt : D.ht p.k < D.ht p.l := by simpa [q.single] using p.order
  obtain ⟨hk,hb,hl,hc⟩ := D.one_unique hh q.single q.earlier lt
    (q.pair.trans (add_comm _ _)) (p.parent.trans (add_comm _ _))
  rw [← hk,← hb,← hl,← hc]
  exact ((Profile.single q).transition x s).1

theorem child_bits (h : x (D.mark j) = 0) :
    x (D.value p.i p.d) = x (D.value p.k p.b) ∧
    x (D.value p.i (!p.d)) = x (D.value p.l p.c) := by
  constructor
  · exact add_right_cancel (by rw [← map_add,← p.left,h,double_zero])
  · exact add_right_cancel (by rw [← map_add,← p.right,h,double_zero])

theorem parent_state {t : F} (h : x (D.mark j) = 0)
    (hk : x (D.value p.k p.b) = t) (hl : x (D.value p.l p.c) = t) :
    x (D.mark p.i) = 0 ∧ ∀ b, x (D.value p.i b) = t := by
  have hm : x (D.mark p.i) = 0 := by rw [p.parent,map_add,hk,hl,double_zero]
  exact ⟨hm,fun b => (active_bit b p.d hm).trans ((p.child_bits x h).1.trans hk)⟩

theorem C_lower (h : Ckey ((Profile.double p).item x s).key) :
    D.symbol x s p.k p.b = 5 ∧ D.symbol x s p.l p.c = 5 ∧
    (D.symbol x s p.i p.d = 5 ∨ D.symbol x s p.i p.d = 6) ∧
    (D.symbol x s p.i (!p.d) = 5 ∨ D.symbol x s p.i (!p.d) = 6) := by
  have a : D.symbol x s p.i p.d ≤ 6 := (digit_range _ _ _).2
  have b : D.symbol x s p.i (!p.d) ≤ 6 := (digit_range _ _ _).2
  have c : D.symbol x s p.k p.b ≤ 6 := (digit_range _ _ _).2
  have d : D.symbol x s p.l p.c ≤ 6 := (digit_range _ _ _).2
  rw [Ckey,p.labels] at h
  omega

theorem B_lower (h : Bkey ((Profile.double p).item x s).key) :
    D.symbol x s p.k p.b = 3 ∧ D.symbol x s p.l p.c = 3 := by
  have a : D.symbol x s p.i p.d ≤ 6 := (digit_range _ _ _).2
  have b : D.symbol x s p.i (!p.d) ≤ 6 := (digit_range _ _ _).2
  have c : D.symbol x s p.k p.b ≤ 6 := (digit_range _ _ _).2
  have d : D.symbol x s p.l p.c ≤ 6 := (digit_range _ _ _).2
  rw [Bkey,p.labels] at h
  omega

theorem C_equiv (q : D.SinglePair p.i) (hh : D.Distinct) (h : x (D.mark j) = 0) :
    Ckey ((Profile.double p).item x s).key ↔ ((Profile.single q).item x s).key = 55 := by
  rw [p.lower_pair x s q hh]
  constructor
  · intro b
    obtain ⟨e,f,_⟩ := p.C_lower x s b
    rw [e,f]
  intro he
  have c : D.symbol x s p.k p.b ≤ 6 := (digit_range _ _ _).2
  have d : D.symbol x s p.l p.c ≤ 6 := (digit_range _ _ _).2
  have u : D.symbol x s p.k p.b = 5 := by omega
  have v : D.symbol x s p.l p.c = 5 := by omega
  obtain ⟨hm,hv⟩ := p.parent_state x h (digit_five _ _ _ |>.mp u).1 (digit_five _ _ _ |>.mp v).1
  rw [Ckey,p.labels,u,v]
  cases h₀ : s p.i <;> cases h₁ : p.d <;> simp [System.symbol,digit,hm,hv,h₀,h₁]

theorem B_equiv (q : D.SinglePair p.i) (hh : D.Distinct) (h : x (D.mark j) = 0) :
    Bkey ((Profile.double p).item x s).key ↔ ((Profile.single q).item x s).key = 33 := by
  rw [p.lower_pair x s q hh]
  constructor
  · intro b
    obtain ⟨e,f⟩ := p.B_lower x s b
    rw [e,f]
  intro he
  have c : D.symbol x s p.k p.b ≤ 6 := (digit_range _ _ _).2
  have d : D.symbol x s p.l p.c ≤ 6 := (digit_range _ _ _).2
  have u : D.symbol x s p.k p.b = 3 := by omega
  have v : D.symbol x s p.l p.c = 3 := by omega
  obtain ⟨hm,hv⟩ := p.parent_state x h (digit_three _ _ _ |>.mp u).1 (digit_three _ _ _ |>.mp v).1
  rw [Bkey,p.labels,u,v]
  cases h₀ : s p.i <;> cases h₁ : p.d <;> simp [System.symbol,digit,hm,hv,h₀,h₁]

end Doubled
end Reservations.Selection.System
#print axioms Reservations.Selection.System.Doubled.C_equiv
#print axioms Reservations.Selection.System.Doubled.B_equiv
