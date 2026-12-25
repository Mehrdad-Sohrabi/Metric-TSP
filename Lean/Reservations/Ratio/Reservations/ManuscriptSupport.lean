import Reservations.ManuscriptFunds
import Reservations.EventCover

/-!
# Exceptional demands sufficient for the mixed and five-slot rows

Only unprotected owners need new funds. A single mixed row needs half
a unit, an overlapping pair shares a unit, and three distinct owners
require a full unit at the active mark. Repeated owners in a five-slot
row reduce to the pair case by parity.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
    {Z : D.Family} {N : J → Totals} {v : Reimbursements Z N}

structure RebateSupport (v : Reimbursements Z N) : Prop where
  single : ∀ (x : Mask A) (s : J → Bool) j i b a, x (D.mark j) = 0 →
    D.Ordinary a → ¬ D.slotRow a → D.mark j = D.value i b+a →
    D.PositiveC x s i b → ¬ (Z j).protectedAt x s → 1/2 ≤ (v j).request x s
  pair : ∀ (x : Mask A) (s : J → Bool) j k i b, x (D.mark j) = 0 →
    x (D.mark k) = 0 → D.mark j = D.mark k + D.value i b →
    D.PositiveC x s i b → ¬ (Z j).protectedAt x s → ¬ (Z k).protectedAt x s →
    1 ≤ (v j).request x s + (v k).request x s
  triple : ∀ (x : Mask A) (s : J → Bool) j i k l b c e, x (D.mark j) = 0 →
    i ≠ k → i ≠ l → k ≠ l → D.mark j = D.value i b+(D.value k c+D.value l e) →
    x (D.mark i) = 0 → x (D.mark k) = 0 → x (D.mark l) = 0 →
    Even (pop (decide (s i = b))+pop (decide (s k = c))+pop (decide (s l = e))) →
    ¬ (Z j).protectedAt x s → 1 ≤ (v j).request x s


variable (h : RebateSupport v) (reg : D.Regular) (hh : D.Distinct)
include h reg hh

theorem RebateSupport.mixed : D.FourMixed (reimbursed v) := by
  intro x s j i b a act ha ns eq hi hx hb
  have low : 1/2 ≤ (v j).available x s := by
    rw [Reimbursement.available]
    split
    · norm_num
    exact h.single x s j i b a act ha ns eq ⟨hi,hx,hb⟩ (by assumption)
  have bound : -1/6 ≤ reimbursed v i b x s := ((reimbursement_size v reg hh 0).range i b x s).1
  linarith only [low,bound,reimbursed_available v reg hh j x s act]

theorem RebateSupport.double {x : Mask A} {s : J → Bool} {j i l : J} {b c e : Bool}
    (act : x (D.mark j) = 0) (ne : D.value i b ≠ D.value i c)
    (eq : D.mark j = D.value i b+(D.value i c+D.value l e))
    (ha : x (D.mark i) = 0) (hc : x (D.mark l) = 0)
    (even : Even (pop (decide (s i = b))+pop (decide (s i = c))+pop (decide (s l = e)))) :
    0 ≤ reimbursed v j true x s + reimbursed v j false x s +
      reimbursed v i b x s + reimbursed v i c x s + reimbursed v l e x s := by
  have hb : c = !b := by cases b <;> cases c <;> first | rfl | exact (ne rfl).elim
  subst c
  rw [← add_assoc,D.partner] at eq
  have bit : x (D.value l e) = 0 := by simpa [eq,ha] using act
  have sign : s l = e := by
    by_contra n
    cases b <;> cases hs : s i <;> norm_num [pop,n,hs,Nat.even_iff] at even
  have cost : 1 ≤ (v j).available x s + (v i).available x s := by
    by_cases hj : (Z j).protectedAt x s
    · rw [Reimbursement.available,ite_eq_left hj]
      exact le_add_of_nonneg_right ((v i).available_bounds x s).1
    by_cases hi : (Z i).protectedAt x s
    · have he : (v i).available x s = 1 := by rw [Reimbursement.available,ite_eq_left hi]
      rw [he]
      exact le_add_of_nonneg_left ((v j).available_bounds x s).1
    simp only [Reimbursement.available,ite_eq_right hj,ite_eq_right hi]
    exact h.pair x s j i l e act ha eq ⟨hc,bit,sign⟩ hj hi
  have hi := reimbursed_available v reg hh i x s ha
  have hj := reimbursed_available v reg hh j x s act
  have hl : -1/6 ≤ reimbursed v l e x s := ((reimbursement_size v reg hh 0).range l e x s).1
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hi,hj,hl,cost]

theorem RebateSupport.five : D.FiveSlots (reimbursed v) := by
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
  have cost : 1 ≤ (v j).available x s := by
    rw [Reimbursement.available]
    split
    · exact le_rfl
    exact h.triple x s j i k l b c e act h₁ h₂ h₃ eq hi hk hl sign (by assumption)
  have low (i b) : -1/6 ≤ reimbursed v i b x s := ((reimbursement_size v reg hh 0).range i b x s).1
  linarith only [cost,low i b,low k c,low l e,reimbursed_available v reg hh j x s act]


/-- Supply only the restricted four-slot test. The other two rows
follow from the uncovered requests. -/
theorem RebateSupport.short
    (h4 : let y := reimbursed v
      ∀ (x : Mask A) (s : J → Bool) j i k b c, x (D.mark j) = 0 →
        D.ht k < D.ht i → D.mark j = D.value i b + D.value k c →
        D.preferred x s (D.value i b) = D.preferred x s (D.value k c) →
        y j true x s + y j false x s + D.slotMinimum x i b + D.slotMinimum x k c < 1 →
        y j true x s + y j false x s + y i b x s + y k c x s <
          booked Z j true x s + booked Z j false x s + booked Z i b x s + booked Z k c x s →
        1 ≤ y j true x s + y j false x s + y i b x s + y k c x s) :
    ShortPanelCuts Z (reimbursed v) where
  mixed x s j i b a act ha ns eq hi hx hb _ := h.mixed reg hh x s j i b a act ha ns eq hi hx hb
  four := h4
  five x s j i k l b c e act ab ac bc eq hi hk hl sign _ :=
    h.five reg hh x s j i k l b c e act ab ac bc eq hi hk hl sign

end Reservations.Selection.System
#print axioms Reservations.Selection.System.RebateSupport.short
