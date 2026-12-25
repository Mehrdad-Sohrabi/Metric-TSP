import Reservations.PortOwner
import Reservations.PrimaryLocalOneLow
/-! # §13. The extra complete-pair charge at an unpaired single, lower case
The ordinary 1024 bound already covers an inactive upper mark.
Only an active upper mark with an uncovered lower sign needs a grid.
The extra term requires a covered residual owner. The coefficients
are given in the physical order of OneLow.basis.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.QSingle
open Finset Classical Parity LocalBits OneHigh
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

def tariff (_a b c d : F) : ℕ :=
  if c = 1 ∧ d = 1 then (if b = 0 then 1056 else 1120) else 1088

def liveCell (z : Bits) (v : F) (s : Signs) : ℕ :=
  if z 0 = 0 ∧ z 1 ≠ 0 ∧ s 0 = true ∧ s 1 = true ∧
    strictCover (z 2) v (z 3) (s 2) (s 3) = true then 1 else 0

def valueAt (a b c d : F) :=
  16 * ∑ z : Bits, ∑ s : Signs, liveCell z (lin a b c d z) s

def freshAt := 8 * ∑ z : Option (Fin 4) → F, ∑ s : Signs, liveCell (z ∘ some) (z none) s

theorem paid : ∀ a b c d : F, (c ≠ 0 ∨ d ≠ 0) →
    1024 + valueAt a b c d = tariff a b c d := by decide +kernel

theorem freshPaid : freshAt = 64 := by decide +kernel

variable {R : Type}

def split : (Option R → F) ≃ ((R → F) × F) where
  toFun x := (fun i => x (some i), x none)
  invFun v := fun x => x.elim v.2 v.1
  left_inv x := by funext i;cases i <;> rfl
  right_inv x := rfl

def liftCell (a : (R → F) → F) (g : (R → F) → Signs → ℝ)
    (x : Option R → F) (s : Signs) :=
  let w := fun i => x (some i)
  if x none = a w then g w s else 0

theorem total_lift [Fintype R] (a : (R → F) → F) (g : (R → F) → Signs → ℝ) :
    tally (liftCell a g) = tally g := by
  unfold tally
  trans ∑ z : (R → F) × F, ∑ s, liftCell a g (split.symm z) s
  · symm
    convert (split (R:=R)).symm.sum_comp (fun x => ∑ s,liftCell a g x s)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  change (∑ v : F, ∑ s : Signs, if v = a w then g w s else 0) = _
  simp only [←ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  congr 1; ext i; simp

theorem law [Fintype R] [DecidableEq R]
    (a : (R → F) → F) (g : (R → F) → Signs → ℕ)
    (k : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+7) = k) :
    32768 * (tally (foldRows (R:=Option R) (fun _ => 0)
      (liftCell a (fun w s => (g w s:ℝ)))) /
      (2:ℝ)^(Fintype.card (Option (Option (Option R))) + Fintype.card (Fin 4))) =
      ((k * ∑ w, ∑ s, g w s : ℕ) : ℝ) := by
  rw [tally_foldRows,total_lift]
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc,
    show (1:ℕ)+(1+(1+4))=7 by decide]
  simp only [tally,Nat.cast_mul,Nat.cast_sum]
  rw [←mul_div_assoc,mul_div_right_comm,n]
  apply congrArg (fun v : ℝ => (k:ℝ) * v)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

end Reservations.Selection.System.Transfer.QSingle
#print axioms Reservations.Selection.System.Transfer.QSingle.paid
#print axioms Reservations.Selection.System.Transfer.QSingle.freshPaid
