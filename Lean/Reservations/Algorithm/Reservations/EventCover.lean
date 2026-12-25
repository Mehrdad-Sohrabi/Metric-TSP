import Reservations.Available

/-!
# Applying the graph allocation to all remaining short rows

The singleton, two-owner, and triple tests use respectively a half,
one split unit, and one full unit. An owner can use its same charge
on every one of the tests in which it occurs.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1150000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {Z : D.Family} {v : Statements Z}

def PositiveC (D : System I J A) (x : Mask A) (s : J → Bool) (i : J) (b : Bool) :=
  x (D.mark i) = 0 ∧ x (D.value i b) = 0 ∧ s i = b

structure EventCover (v : Statements Z) : Prop where
  single : ∀ (x : Mask A) (s : J → Bool) j i b a, x (D.mark j) = 0 →
    D.Ordinary a → ¬ D.slotRow a → D.mark j = D.value i b+a →
    D.PositiveC x s i b → 1/2 ≤ (v j).available x s
  pair : ∀ (x : Mask A) (s : J → Bool) j k i b, x (D.mark j) = 0 →
    x (D.mark k) = 0 → D.mark j = D.mark k + D.value i b →
    D.PositiveC x s i b → 1 ≤ (v j).available x s + (v k).available x s
  triple : ∀ (x : Mask A) (s : J → Bool) j i k l b c e, x (D.mark j) = 0 →
    i ≠ k → i ≠ l → k ≠ l → D.mark j = D.value i b+(D.value k c+D.value l e) →
    x (D.mark i) = 0 → x (D.mark k) = 0 → x (D.mark l) = 0 →
    Even (pop (decide (s i = b))+pop (decide (s k = c))+pop (decide (s l = e))) →
    1 ≤ (v j).available x s

variable (h : EventCover v) (reg : D.Regular) (hh : D.Distinct)
include h reg hh

theorem EventCover.mixed : D.FourMixed (firm Z v) := by
  intro x s j i b a act ha ns eq hi hx hb
  have low := h.single x s j i b a act ha ns eq ⟨hi,hx,hb⟩
  have bound : -1/6 ≤ firm Z v i b x s := ((settlement_size Z v reg hh 0).range i b x s).1
  linarith only [low,bound,settled_available Z v reg hh j x s act]

theorem EventCover.double {x : Mask A} {s : J → Bool} {j i l : J} {b c e : Bool}
    (act : x (D.mark j) = 0) (ne : D.value i b ≠ D.value i c)
    (eq : D.mark j = D.value i b+(D.value i c+D.value l e))
    (ha : x (D.mark i) = 0) (hc : x (D.mark l) = 0)
    (even : Even (pop (decide (s i = b))+pop (decide (s i = c))+pop (decide (s l = e)))) :
    0 ≤ firm Z v j true x s + firm Z v j false x s +
      firm Z v i b x s + firm Z v i c x s + firm Z v l e x s := by
  have hb : c = !b := by cases b <;> cases c <;> first | rfl | exact (ne rfl).elim
  subst c
  rw [← add_assoc,D.partner] at eq
  have bit : x (D.value l e) = 0 := by simpa [eq,ha] using act
  have sign : s l = e := by
    by_contra n
    cases b <;> cases hs : s i <;> norm_num [pop,n,hs,Nat.even_iff] at even
  have cost := h.pair x s j i l e act ha eq ⟨hc,bit,sign⟩
  have hi := settled_available Z v reg hh i x s ha
  have hj := settled_available Z v reg hh j x s act
  have hl : -1/6 ≤ firm Z v l e x s := ((settlement_size Z v reg hh 0).range l e x s).1
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hi,hj,hl,cost]

theorem EventCover.five : D.FiveSlots (firm Z v) := by
  intro x s j i k l b c e act ab ac bc eq hi hk hl sign
  by_cases h₁ : i = k
  · subst k
    exact h.double reg hh act ab eq hi hl sign
  by_cases h₂ : i = l
  · subst l
    rw [add_right_comm]
    rw [add_comm (D.value k c)] at eq
    rw [add_right_comm] at sign
    exact h.double reg hh act ac eq hi hk sign
  by_cases h₃ : k = l
  · subst l
    rw [add_comm (D.value i b),add_assoc] at eq
    rw [add_assoc,add_comm (pop _)] at sign
    linarith only [h.double reg hh act bc eq hk hi sign]
  have cost := h.triple x s j i k l b c e act h₁ h₂ h₃ eq hi hk hl sign
  have low (i b) : -1/6 ≤ firm Z v i b x s := ((settlement_size Z v reg hh 0).range i b x s).1
  linarith only [cost,low i b,low k c,low l e,settled_available Z v reg hh j x s act]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.EventCover.five
