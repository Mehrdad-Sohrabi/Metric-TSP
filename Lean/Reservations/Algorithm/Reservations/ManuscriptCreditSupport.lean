import Reservations.ManuscriptCredit
import Reservations.ManuscriptFour

/-!
# Reducing the required requests by prepaid slot credit

Only the residual demand at unprotected owners must be met. The
credit is a function of the unadjusted profile and designation.
Checking the stronger full requests is also sufficient.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
    {Z : D.Family} {N : J → Totals} {v : Reimbursements Z N}

structure CreditSupport (v : Reimbursements Z N) : Prop where
  single : ∀ (x : Mask A) (s : J → Bool) j i b a, x (D.mark j) = 0 →
    D.Ordinary a → ¬ D.slotRow a → D.mark j = D.value i b+a →
    D.PositiveC x s i b → ¬ (Z j).protectedAt x s → 1/2 ≤ (v j).request x s + slotCredit Z i b x s
  pair : ∀ (x : Mask A) (s : J → Bool) j k i b, x (D.mark j) = 0 →
    x (D.mark k) = 0 → D.mark j = D.mark k + D.value i b →
    D.PositiveC x s i b → ¬ (Z j).protectedAt x s → ¬ (Z k).protectedAt x s →
    1 ≤ (v j).request x s + (v k).request x s + slotCredit Z i b x s
  triple : ∀ (x : Mask A) (s : J → Bool) j i k l b c e, x (D.mark j) = 0 →
    i ≠ k → i ≠ l → k ≠ l → D.mark j = D.value i b+(D.value k c+D.value l e) →
    x (D.mark i) = 0 → x (D.mark k) = 0 → x (D.mark l) = 0 →
    Even (pop (decide (s i = b))+pop (decide (s k = c))+pop (decide (s l = e))) →
    ¬ (Z j).protectedAt x s → 1 ≤ (v j).request x s + slotCredit Z i b x s +
      slotCredit Z k c x s + slotCredit Z l e x s


theorem RebateSupport.credit (h : RebateSupport v) : CreditSupport v where
  single x s j i b a act ha ns eq pc off :=
    (h.single x s j i b a act ha ns eq pc off).trans
      (le_add_of_nonneg_right (slotCredit_nn Z i b x s))
  pair x s j k i b aj ak eq pc oj ok :=
    (h.pair x s j k i b aj ak eq pc oj ok).trans
      (le_add_of_nonneg_right (slotCredit_nn Z i b x s))
  triple x s j i k l b c e act h1 h2 h3 eq hi hk hl sign off := by
    have ht := h.triple x s j i k l b c e act h1 h2 h3 eq hi hk hl sign off
    linarith only [ht,slotCredit_nn Z i b x s,slotCredit_nn Z k c x s,slotCredit_nn Z l e x s]

variable (h : CreditSupport v) (reg : D.Regular) (hh : D.Distinct)
include h reg hh

theorem CreditSupport.mixed : D.FourMixed (reimbursed v) := by
  intro x s j i b a act ha ns eq hi hx hb
  have low : 1/2 ≤ (v j).available x s + slotCredit Z i b x s := by
    rw [Reimbursement.available]
    split
    · linarith only [slotCredit_nn Z i b x s]
    exact h.single x s j i b a act ha ns eq ⟨hi,hx,hb⟩ (by assumption)
  have bound := slotCredit_le v reg hh i b x s hi
  linarith only [low,bound,reimbursed_available v reg hh j x s act]

theorem CreditSupport.double {x : Mask A} {s : J → Bool} {j i l : J} {b c e : Bool}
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
  have cost : 1 ≤ (v j).available x s + (v i).available x s + slotCredit Z l e x s := by
    by_cases hj : (Z j).protectedAt x s
    · rw [Reimbursement.available,ite_eq_left hj]
      linarith only [((v i).available_bounds x s).1,slotCredit_nn Z l e x s]
    by_cases hi : (Z i).protectedAt x s
    · have he : (v i).available x s = 1 := by rw [Reimbursement.available,ite_eq_left hi]
      rw [he]
      linarith only [((v j).available_bounds x s).1,slotCredit_nn Z l e x s]
    simp only [Reimbursement.available,ite_eq_right hj,ite_eq_right hi]
    exact h.pair x s j i l e act ha eq ⟨hc,bit,sign⟩ hj hi
  have hi := reimbursed_available v reg hh i x s ha
  have hj := reimbursed_available v reg hh j x s act
  have hl := slotCredit_le v reg hh l e x s hc
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hi,hj,hl,cost]

theorem CreditSupport.five : D.FiveSlots (reimbursed v) := by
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
  have cost : 1 ≤ (v j).available x s + slotCredit Z i b x s + slotCredit Z k c x s +
      slotCredit Z l e x s := by
    rw [Reimbursement.available]
    split
    · linarith only [slotCredit_nn Z i b x s,slotCredit_nn Z k c x s,slotCredit_nn Z l e x s]
    exact h.triple x s j i k l b c e act h₁ h₂ h₃ eq hi hk hl sign (by assumption)
  linarith only [cost,slotCredit_le v reg hh i b x s hi,slotCredit_le v reg hh k c x s hk,
    slotCredit_le v reg hh l e x s hl,reimbursed_available v reg hh j x s act]


/-- Supply only the restricted four-slot test. The other two rows
follow from the uncovered requests. -/
theorem CreditSupport.short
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

omit h reg hh in
def Transfers.of_credit (source : Reimbursements Z N) (g : D.Regular) (distinct : D.Distinct)
    (rest : D.ChildRestriction) (cover : CreditSupport source) (support : DonorSupport source) :
    Transfers Z N where
  source := source
  cuts := ShortPanelCuts.of_all
    ⟨cover.mixed g distinct,support.four g distinct rest,cover.five g distinct⟩

end Reservations.Selection.System
#print axioms Reservations.Selection.System.CreditSupport.short
#print axioms Reservations.Selection.System.Transfers.of_credit
