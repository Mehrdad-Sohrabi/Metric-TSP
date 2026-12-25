import Reservations.RawRules

/-!
# Which actual slot receives the checked positive and negative amounts
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 900000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  {j : J} {x : Mask A} {s : J → Bool} {b : Bool}

theorem active_bit (b c : Bool) (h : x (D.mark j) = 0) :
    x (D.value j b) = x (D.value j c) := by
  have e : x (D.value j true) = x (D.value j false) :=
    add_right_cancel (by rw [← map_add,D.partner,Bool.not_true,h,double_zero])
  cases b <;> cases c <;> first | rfl | exact e | exact e.symm

theorem Profile.stateC (p : D.Profile j) (b : Bool) (s : J → Bool)
    (h : x (D.mark j) = 0) :
    (state (p.addr x s) == 2) = decide (x (D.value j b) = 0) := by
  rw [p.addr_val]
  rcases binary (x (D.value j b)) with e|e <;>
    simp [state,h,active_bit p.zero b h,e]

theorem Profile.neg_iff (p : D.Profile j) (b : Bool) (s : J → Bool)
    (h : x (D.mark j) = 0) :
    rightBit (p.addr x s) = (p.zero ^^ b) ↔ s j ≠ b := by
  rw [p.addr_val]
  simp [rightBit,h]
  cases p.zero <;> cases s j <;> cases b <;> decide

theorem Profile.price_cell (p : D.Profile j) (b : Bool) (s : J → Bool)
    (h : x (D.mark j) = 0) :
    validActive (number p.code) (decide (x (D.value j b) = 0)) (rightBit (p.addr x s))
      (p.item x s) = true := by
  rw [← p.stateC b s h]
  exact p.active x s h

theorem Profile.no_history (p : D.Profile j) (s : J → Bool)
    (h : x (D.mark j) = 0) (low : number p.code < 330) :
    (p.item x s).history = [] := by
  have he := p.price_cell true s h
  simp only [validActive,Bool.and_eq_true] at he
  have ho := he.1.1.1.1.1.2
  rw [ite_eq_right low.not_ge] at ho
  exact List.isEmpty_iff.mp ho

theorem Profile.nominal (p : D.Profile j) (Z : D.Family) (b : Bool) (s : J → Bool)
    (h : x (D.mark j) = 0) (low : number p.code < 330) :
    let c := p.item x s
    let n := rightBit (p.addr x s)
    padding (fun a => (p.ledger Z x s a b:ℝ)/(unit:ℝ))/4 =
      if s j = b then (c.pos n:ℝ)/(unit:ℝ) else (c.neg n:ℝ)/(unit:ℝ) := by
  intro c n
  have e := p.neg_iff b s h
  simp only [ledger,active_full (p.state_ne s h),padding,Selection.debit,bump,p.no_history s h low]
  unfold c n
  by_cases hs : s j = b <;> simp [e,hs] <;> ring

theorem raw_rules (Z : D.Family) (w : J → Bool → ℝ) (j : J) (b : Bool) (s : J → Bool)
    (h : x (D.mark j) = 0) (low : number (Z j).code < 330) :
    let p := Z j
    Exceptions (number p.code) (decide (x (D.value j b) = 0)) (p.item x s).key
      (rawPayment Z w j (!s j) x s) (rawPayment Z w j (s j) x s) := by
  intro p
  simp only [rawPayment,booked,h,ne_eq,not_true_eq_false,false_and,ite_false]
  rw [p.nominal Z _ s h low,p.nominal Z _ s h low]
  simp only [Bool.eq_not_self,ite_false,ite_true]
  exact cell_exceptions (p.price_cell b s h)

end Reservations.Selection.System
#print axioms Reservations.Selection.System.raw_rules
