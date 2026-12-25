import Reservations.QDoublePrior
/-! # §13. Complete-pair excess for double owners, evaluated on the two lower planes -/
noncomputable section
namespace Reservations.Selection.System.Transfer.QDouble
open Finset Classical Parity LocalBits UpperPanel LowerPanel
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
def cell (z : Base) (a d : F) (s : Coins) : ℕ :=
  if a = 0 ∧ d ≠ 0 ∧ s 0 = true ∧ s 1 = true ∧
    priorCover (z 0) (z 0) (z 1) (z 2) (z 3) (s 2) (s 3) (s 4) = true then 1 else 0

def partner := 8 * ∑ z : Base, ∑ s : Coins, cell z (z 0 + z 1) (z 1) s
theorem partner_value : partner = 32 := by decide +kernel

variable {R : Type}

def split : (Option R → F) ≃ ((R → F) × F) where
  toFun x := (fun i => x (some i), x none)
  invFun v := fun x => x.elim v.2 v.1
  left_inv x := by funext i;cases i <;> rfl
  right_inv x := rfl

def liftCell (a : (R → F) → F) (g : (R → F) → Coins → ℝ)
    (x : Option R → F) (s : Coins) :=
  let w := fun i => x (some i)
  if x none = a w then g w s else 0

theorem total_lift [Fintype R] (a : (R → F) → F) (g : (R → F) → Coins → ℝ) :
    tally (liftCell a g) = tally g := by
  unfold tally
  trans ∑ z : (R → F) × F, ∑ s, liftCell a g (split.symm z) s
  · symm
    convert (split (R:=R)).symm.sum_comp (fun x => ∑ s,liftCell a g x s)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  change (∑ v : F, ∑ s : Coins, if v = a w then g w s else 0) = _
  simp only [←ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  congr 1; ext i; simp

theorem law [Fintype R] [DecidableEq R]
    (a : (R → F) → F) (g : (R → F) → Coins → ℕ)
    (k : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+8) = k) :
    32768 * (tally (UpperPanel.extend (R:=Option R) (fun _ => 0)
      (liftCell a (fun w s => (g w s:ℝ)))) /
      (2:ℝ)^(Fintype.card (Option (Option (Option R))) + Fintype.card (Fin 5))) =
      ((k * ∑ w, ∑ s, g w s : ℕ) : ℝ) := by
  rw [UpperPanel.tally_extend,total_lift]
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc,
    show (1:ℕ)+(1+(1+5))=8 by decide]
  simp only [tally,Nat.cast_mul,Nat.cast_sum]
  rw [←mul_div_assoc,mul_div_right_comm,n]
  apply congrArg (fun v : ℝ => (k:ℝ) * v)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)


end Reservations.Selection.System.Transfer.QDouble
#print axioms Reservations.Selection.System.Transfer.QDouble.partner_value
