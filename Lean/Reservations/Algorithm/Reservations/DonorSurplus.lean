import Reservations.DonorPhysical

/-!
# §13, accounting for a smaller actual primary bill

Removing a funded event from the primary can put demand back on an
incident edge. Both state budgets recover the same amount. A correction
may go to a single neighbor, or be split between two neighbors. The
weights in the path test are essential for this comparison.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {i j k l : J}
    {p : D.SinglePair j}

def surplus (Z : D.Family) (raw : J → ℕ) (j : J) : ℝ :=
  if representedPath D j then max 0 ((localCount Z raw j:ℝ) - primaryCount Z j) else 0

def enlarged (Z : D.Family) (raw : J → ℕ) (j : J) (C : Bool) :=
  TwoFlows.reserved Z raw j C + surplus Z raw j

theorem surplus_nn (Z : D.Family) (raw : J → ℕ) (j : J) : 0 ≤ surplus Z raw j := by
  unfold surplus
  split
  · exact le_max_left ..
  exact le_rfl

theorem enlarged_nn (Z : D.Family) (raw : J → ℕ) (j : J) (C : Bool) :
    0 ≤ enlarged Z raw j C :=
  add_nonneg (TwoFlows.nonnegative ..) (surplus_nn ..)

theorem enlarged_bound (hz : Z j = .single p) (path : representedPath D j)
    (pri : primaryCount Z j ≤ firstCount p (raw j))
    (paid : TwoFlows.rho p ≤ TwoFlows.allowance p (firstCount p (raw j))) (C : Bool) :
    enlarged Z raw j C ≤ price p (firstCount p (raw j)) C - primaryCount Z j := by
  have pos : 0 ≤ price p (firstCount p (raw j)) C - firstCount p (raw j) := by
    rw [TwoFlows.residual]
    split <;> linarith only [paid,TwoFlows.rho_pos p]
  simp only [enlarged,surplus,TwoFlows.reserved,path,↓reduceIte,hz,local_single raw p hz,
    max_eq_right pos,max_eq_right (sub_nonneg.mpr pri)]
  linarith

theorem enlarged_clear (off : ¬representedPath D j) (Z : D.Family) (raw : J → ℕ) (C : Bool) :
    enlarged Z raw j C = 0 := by simp [enlarged,surplus,TwoFlows.reserved,off]

theorem enlarged_cost (Z : D.Family) (raw : J → ℕ) (w : J → ℕ)
    (j : J) (hw : Score.validWeight (w j)) :
    vertex (enlarged Z raw) w j = stateCost (TwoFlows.reserved Z raw) j (w j) -
      w j * surplus Z raw j := by
  have swap (a b c : ℝ) : min (a+c) (b+c) = min a b + c := min_add_add_right ..
  unfold Score.validWeight at hw
  unfold vertex stateCost PathHall.room enlarged PathHall.available
  rcases (show w j = 1 ∨ w j = 2 by omega) with e|e <;>
    rw [e] <;> norm_num [swap] <;> ring

/-- The two directed allowances for one unordered edge. -/
def adjusted (Z : D.Family) (e : J → J → ℝ) (i j : J) :=
  edgeCount Z i j - (e i j + e j i)

theorem adjusted_symm (Z : D.Family) (e : J → J → ℝ) (i j : J) :
    adjusted Z e j i = adjusted Z e i j := by
  rw [adjusted,adjusted,edgeCount_symm Z i j,add_comm]

structure Splits (Z : D.Family) (raw : J → ℕ) (e : J → J → ℝ) : Prop where
  nn : ∀ {j k}, Adj Z j k → 0 ≤ e j k
  one : ∀ {j k}, Adj Z j k → e j k ≤ surplus Z raw j
  two : ∀ {j k l}, Adj Z j k → Adj Z j l → k ≠ l → e j k + e j l ≤ surplus Z raw j

namespace Splits
variable {e : J → J → ℝ} (S : Splits Z raw e) (w : J → ℕ) (hw : ∀ j, w j ≤ 2)
include S
theorem outside (h : Adj Z j k) : (w j:ℝ) * e j k ≤ w j * surplus Z raw j :=
  mul_le_mul_of_nonneg_left (S.one h) (Nat.cast_nonneg _)

theorem inside (h : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l) :
    (w j:ℝ) * e j k + w j * e j l ≤ w j * surplus Z raw j := by
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (S.two h g ne) (Nat.cast_nonneg _)

include hw
theorem compare (h : Adj Z j k) :
    edge Z w j k ≤ (w j:ℝ) * w k * adjusted Z e j k / 2 + w j * e j k + w k * e k j := by
  have u (a : J) : (w a:ℝ) ≤ 2 := by exact_mod_cast hw a
  have x := mul_le_mul_of_nonneg_left (u k) (mul_nonneg (Nat.cast_nonneg (w j)) (S.nn h))
  have y := mul_le_mul_of_nonneg_left (u j) (mul_nonneg (Nat.cast_nonneg (w k)) (S.nn h.symm))
  rw [edge_value,adjusted]
  linarith only [x,y]
end Splits

end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.enlarged_bound
