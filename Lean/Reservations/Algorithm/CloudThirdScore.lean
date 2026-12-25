import CloudThirdStart
import Reservations.First

/-! A sum of conditional row and owner costs. At the last step this
upper bounds the negative of the actual quotient price. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def thirdError : ℝ := 1/1000000000

variable (k : ℕ) (x : Mask A) (s : J → Bool)

def itemCost (a : A) (w : ℝ) := (D.upper 40 k x a (-w) - 7*w)/12

def ownerCost (j : J) (h : Hint J) (w r t : ℝ) :=
  D.itemCost k x (D.mark j) w + D.itemCost k x (D.value j true) r +
  D.itemCost k x (D.value j false) t + 2/3 * D.jointLoss k x s j h w r t

theorem item_toss (a : A) (w : ℝ) :
    D.toss k x s (fun y _ => D.itemCost (k+1) y a w) ≤ D.itemCost k x a w := by
  rw [D.toss_mask]
  have h := D.change_upper 40 k x a (-w)
  unfold itemCost change
  unfold change at h
  linarith only [h]

theorem owner_toss (hh : D.Distinct) (hc : D.Coordinates) (hk : k < D.n)
    (j : J) {h : Hint J} (ha : D.advised j h) (w r t : ℝ) :
    D.toss k x s (fun y u => D.ownerCost (k+1) y u j h w r t) ≤ D.ownerCost k x s j h w r t := by
  unfold ownerCost
  rw [D.toss_add,D.toss_add,D.toss_add,D.toss_mul]
  exact add_le_add (add_le_add (add_le_add (D.item_toss _ _ _ _ _) (D.item_toss _ _ _ _ _))
    (D.item_toss _ _ _ _ _)) (mul_le_mul_of_nonneg_left
    (D.joint_toss _ _ _ _ (hh.nz j) hk hc ha _ _ _) (by norm_num))

theorem item_initial (hc : D.Coordinates) {a : A} (ha : D.Below D.n a) (w : ℝ) :
    D.itemCost 0 0 a w ≤ -D.fairPart a w + tailCost * |w| := by
  have h := D.upper_cost hc a (-w) ha
  rw [abs_neg] at h
  unfold itemCost fairPart
  linarith only [h,mul_nonneg (show 0 ≤ tailCost by norm_num [tailCost]) (abs_nonneg w)]

theorem owner_initial (hh : D.Distinct) (hc : D.Coordinates)
    (j : J) {h : Hint J} (ha : D.advised j h) (w r t : ℝ) (hw : 0 ≤ w) :
    D.ownerCost 0 0 (fun _ => false) j h w r t ≤
      -D.thirdPrice j w r t + thirdError*(|w|+|r|+|t|) := by
  obtain ⟨L,hL,hs⟩ := D.joint_initial j hh hc ha w r t hw
  have hp := D.mean_price j hh hc hL ha w r t
  have h₁ := D.item_initial hc (D.mark_below j) w
  have h₂ := D.item_initial hc (D.value_below j true) r
  have h₃ := D.item_initial hc (D.value_below j false) t
  unfold ownerCost thirdError
  unfold tailCost at hs h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,hp,hs,abs_nonneg w,abs_nonneg r,abs_nonneg t]

theorem item_final {a : A} (ha : D.Below D.n a) (w : ℝ) :
    D.itemCost D.n x a w + 2/3 * (w * D.rowLoss D.n x s a) =
      -(w * selectionPrice (D.L x s D.n) x a) := by
  rw [itemCost,D.upper_known ha,rowLoss]
  have he : selectionPrice (D.L x s D.n) x a =
      1/2 + miss a x /6 - 2/3 * miss a x * ind (a ∈ D.L x s D.n) := by
    unfold selectionPrice miss ind
    split_ifs <;> rfl
  rw [he,miss_char]
  ring

theorem owner_final (j : J) (h : Hint J) (w r t : ℝ) :
    let f := selectionPrice (D.L x s D.n) x;
    -(w * f (D.mark j) + r*f (D.value j true) + t*f (D.value j false)) ≤
      D.ownerCost D.n x s j h w r t := by
  dsimp only
  have h₁ := D.item_final x s (D.mark_below j) w
  have h₂ := D.item_final x s (D.value_below j true) r
  have h₃ := D.item_final x s (D.value_below j false) t
  have he (b : Bool) : 0 ≤ D.rowLoss D.n x s (D.value j b) :=
    mul_nonneg (miss_bounds _ _).1 (ind_nonneg _)
  rw [ownerCost,jointLoss,ite_eq_left (D.bound j),actualLoss]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right (le_max_left r 0) (he true),
    mul_le_mul_of_nonneg_right (le_max_left t 0) (he false)]
end Reservations.Selection.System
#print axioms Reservations.Selection.System.owner_final
