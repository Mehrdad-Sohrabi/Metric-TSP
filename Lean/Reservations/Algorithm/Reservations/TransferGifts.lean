import Reservations.TransferDonors

/-!
# Full payment by a negative type-zero slot

Rule 2 in the primary type-one tests may discard a triple if a negative
slot of an unrepresented owner is already receiving a full increase.
Such a slot is guaranteed to provide the increase even when its booked
payment is at the floor.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {N : J → Totals} {v : Reimbursements Z N}

/-- For a type-zero negative slot, add the required increase to the
guaranteed cover alternatives. -/
def slotGift (v : Reimbursements Z N) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  max (slotCredit Z i b x s)
    (if number (Z i).code = 0 ∧ s i ≠ b then (v i).request x s else 0)

theorem slotGift_nn (v : Reimbursements Z N) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ slotGift v i b x s :=
  (slotCredit_nn Z i b x s).trans (le_max_left _ _)

theorem slotGift_le (v : Reimbursements Z N) (reg : D.Regular) (hh : D.Distinct)
    (i : J) (b : Bool) (x : Mask A) (s : J → Bool) (act : x (D.mark i) = 0) :
    -1/6 + 5/6 * slotGift v i b x s ≤ reimbursed v i b x s := by
  have init := slotCredit_le v reg hh i b x s act
  unfold slotGift
  split
  next test =>
    rcases le_total ((v i).request x s) (slotCredit Z i b x s) with a|a
    · rwa [max_eq_left a]
    rw [max_eq_right a,reimbursed,active_reimbursed _ _ _ _ _ act]
    have floor := base_le Z i b x s
    rw [active_floor act (b:=b)] at floor
    simp only [rawPayment,ne_eq,act,not_true_eq_false,false_and,ite_false]
    obtain ⟨hi,hn⟩ := test
    cases v i with
    | single t _ => have := t.layout;omega
    | child t => have := t.layout;omega
    | plain t => omega
    | zero t =>
      simp only [Reimbursement.request,Reimbursement.cost,Reimbursement.inc,hn,decide_false,
        ZeroSources.shift]
      linarith only [floor,(t.pointwise reg hh b (decide (x (D.value i b) = 0)) x s).1]
  rw [max_eq_left (slotCredit_nn Z i b x s)]
  exact init

structure GiftSupport (v : Reimbursements Z N) : Prop where
  single : ∀ (x : Mask A) (s : J → Bool) j i b a, x (D.mark j) = 0 →
    D.Ordinary a → ¬ D.slotRow a → D.mark j = D.value i b+a →
    D.PositiveC x s i b → ¬ (Z j).protectedAt x s → 1/2 ≤ (v j).request x s + slotGift v i b x s
  pair : ∀ (x : Mask A) (s : J → Bool) j k i b, x (D.mark j) = 0 →
    x (D.mark k) = 0 → D.mark j = D.mark k + D.value i b →
    D.PositiveC x s i b → ¬ (Z j).protectedAt x s → ¬ (Z k).protectedAt x s →
    1 ≤ (v j).request x s + (v k).request x s + slotGift v i b x s
  triple : ∀ (x : Mask A) (s : J → Bool) j i k l b c e, x (D.mark j) = 0 →
    i ≠ k → i ≠ l → k ≠ l → D.mark j = D.value i b+(D.value k c+D.value l e) →
    x (D.mark i) = 0 → x (D.mark k) = 0 → x (D.mark l) = 0 →
    Even (pop (decide (s i = b))+pop (decide (s k = c))+pop (decide (s l = e))) →
    ¬ (Z j).protectedAt x s → 1 ≤ (v j).request x s + slotGift v i b x s +
      slotGift v k c x s + slotGift v l e x s

variable (h : GiftSupport v) (reg : D.Regular) (hh : D.Distinct)
include h reg hh

theorem GiftSupport.mixed : D.FourMixed (reimbursed v) := by
  intro x s j i b a act ha ns eq hi hx hb
  have low : 1/2 ≤ (v j).available x s + slotGift v i b x s := by
    rw [Reimbursement.available]
    split
    · linarith only [slotGift_nn v i b x s]
    exact h.single x s j i b a act ha ns eq ⟨hi,hx,hb⟩ (by assumption)
  have bound := slotGift_le v reg hh i b x s hi
  linarith only [low,bound,reimbursed_available v reg hh j x s act]

theorem GiftSupport.double {x : Mask A} {s : J → Bool} {j i l : J} {b c e : Bool}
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
  have cost : 1 ≤ (v j).available x s + (v i).available x s + slotGift v l e x s := by
    by_cases hj : (Z j).protectedAt x s
    · rw [Reimbursement.available,ite_eq_left hj]
      linarith only [((v i).available_bounds x s).1,slotGift_nn v l e x s]
    by_cases hi : (Z i).protectedAt x s
    · have he : (v i).available x s = 1 := by rw [Reimbursement.available,ite_eq_left hi]
      rw [he]
      linarith only [((v j).available_bounds x s).1,slotGift_nn v l e x s]
    simp only [Reimbursement.available,ite_eq_right hj,ite_eq_right hi]
    exact h.pair x s j i l e act ha eq ⟨hc,bit,sign⟩ hj hi
  have hi := reimbursed_available v reg hh i x s ha
  have hj := reimbursed_available v reg hh j x s act
  have hl := slotGift_le v reg hh l e x s hc
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hi,hj,hl,cost]

theorem GiftSupport.five : D.FiveSlots (reimbursed v) := by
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
  have cost : 1 ≤ (v j).available x s + slotGift v i b x s + slotGift v k c x s +
      slotGift v l e x s := by
    rw [Reimbursement.available]
    split
    · linarith only [slotGift_nn v i b x s,slotGift_nn v k c x s,slotGift_nn v l e x s]
    exact h.triple x s j i k l b c e act h₁ h₂ h₃ eq hi hk hl sign (by assumption)
  linarith only [cost,slotGift_le v reg hh i b x s hi,slotGift_le v reg hh k c x s hk,
    slotGift_le v reg hh l e x s hl,reimbursed_available v reg hh j x s act]

omit h reg hh in
def paidTransfers (source : Reimbursements Z N) (g : D.Regular) (distinct : D.Distinct)
    (rest : D.ChildRestriction) (cover : GiftSupport source) (support : DonorSupport source) :
    Transfers Z N where
  source := source
  cuts := ShortPanelCuts.of_all
    ⟨cover.mixed g distinct,support.four g distinct rest,cover.five g distinct⟩
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.paidTransfers
