import Reservations.TransferDraw
import Reservations.TransferTable

/-!
# Strict shares and the equal-top split

The shared event has a unique singleton. A strict event goes to its
higher mark top. At equal tops a single share is enough, indexed by
the endpoint order. A complementary share is charged to the other end.
The actual split may depend on the mask and the designation.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1200000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

def level (D : System I J A) (j : J) := D.height (D.mark j)

theorem seen_from_higher (reg : D.Regular) (hh : D.Distinct)
    {i j k : J} {b : Bool} (eq : D.mark j = D.mark k + D.value i b)
    (le : level D k ≤ level D j) : D.ht i < D.ht j := by
  have hj := D.height_top reg (hh.nz j)
  have hk := D.height_top reg (hh.nz k)
  have lt := D.lower_top hj (D.mark_lower j)
  unfold level at le
  have vis : D.Below (D.ht j) (D.value i b) := by
    rw [← cancel_left eq]
    exact D.below_add (D.mark_lower j) (fun l hl => hk.1 l (by omega))
  exact D.lower_top (D.top _ _) vis

theorem shared_below (reg : D.Regular) (hh : D.Distinct)
    {i j k : J} {b : Bool} (eq : D.mark j = D.mark k + D.value i b)
    (tie : level D k = level D j) : D.ht i < level D j := by
  have hj := D.height_top reg (hh.nz j)
  have hk := D.height_top reg (hh.nz k)
  unfold level at *
  rw [tie] at hk
  apply D.lower_top (D.top i b)
  rw [← cancel_left eq]
  intro l hl
  rcases hl.eq_or_lt with e|lt
  · rw [← e,map_add,hj.2,hk.2,double_zero]
  rw [map_add,hj.1 l lt,hk.1 l lt,zero_add]

theorem strict_top (reg : D.Regular) (hh : D.Distinct)
    {i j k : J} {b : Bool} (eq : D.mark j = D.mark k + D.value i b)
    (lt : level D k < level D j) : D.ht i = level D j := by
  have hj := D.height_top reg (hh.nz j)
  have hk := D.height_top reg (hh.nz k)
  unfold level at *
  have low : D.Below (D.height (D.mark j)) (D.mark k) := fun l hl => hk.1 l (by omega)
  have h := top_add_below hj low
  rw [cancel_left eq] at h
  exact D.unique_top (D.top _ _) h

variable [Fintype J]
/-- Specify only the share of the later owner at an equal top. -/
structure Split (D : System I J A) where
  share : J → J → J → Bool → Draw J A
  bounds : ∀ j k i b x s, 0 ≤ share j k i b x s ∧ share j k i b x s ≤ 1

namespace Split
variable (z : Split D)

def amount (j k i : J) (b : Bool) : Draw J A :=
  if level D k < level D j then fun _ _ => 1
  else if level D j < level D k then fun _ _ => 0
  else if D.ht k < D.ht j then z.share j k i b
  else fun x s => 1 - z.share k j i b x s

theorem valid (j k i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ z.amount j k i b x s ∧ z.amount j k i b x s ≤ 1 := by
  unfold amount
  split_ifs
  · norm_num
  · norm_num
  · exact z.bounds j k i b x s
  constructor <;> linarith only [z.bounds k j i b x s]

theorem complement {j k i : J} {b : Bool}
    (eq : D.mark j = D.mark k + D.value i b) (x : Mask A) (s : J → Bool) :
    z.amount j k i b x s + z.amount k j i b x s = 1 := by
  have ne : D.ht j ≠ D.ht k := by
    intro e
    have hjk := D.inj e
    subst k
    have he := cancel_left eq
    rw [double_zero] at he
    exact one_ne_zero (((D.top i b).2).symm.trans (by rw [← he,map_zero]))
  unfold amount
  split_ifs <;> first | omega | ring

def draw (reg : D.Regular) (hh : D.Distinct) : D.DrawShares where
  σ := z.amount
  nonneg j k i b x s := (z.valid j k i b x s).1
  le_one j k i b x s := (z.valid j k i b x s).2
  sees j k i b eq no x s := by
    have lt : level D j < level D k :=
      lt_of_not_ge (fun le => no (seen_from_higher reg hh eq le))
    simp [amount,lt,lt.asymm]
  cover x s j k i b ev := (z.complement ev.2.2.1 x s).ge

/-- A static fractional split. -/
def fixed (u : J → J → J → Bool → ℝ)
    (hu : ∀ j k i b, 0 ≤ u j k i b ∧ u j k i b ≤ 1) : Split D where
  share j k i b _ _ := u j k i b
  bounds j k i b _ _ := hu j k i b

theorem fixed_local (reg : D.Regular) (hh : D.Distinct)
    (u : J → J → J → Bool → ℝ) (hu : ∀ j k i b, 0 ≤ u j k i b ∧ u j k i b ≤ 1) :
    ((fixed u hu).draw reg hh).Local := by
  intro j k i b _ _
  change D.Readable _ ((fixed u hu).amount j k i b)
  unfold amount
  split_ifs <;> exact Readable.const _

/-- The represented endpoint takes (1-η)z in state B and (1+η)z
in state C. This is evaluated under the active endpoint condition,
so either bit of the endpoint identifies its state. -/
def shifted {D : System I J A} (j : J) (u η : ℝ) : Draw J A :=
  fun x _ => if x (D.value j true) = 0 then (1+η)*u else (1-η)*u

theorem shifted_range (j : J) {u η : ℝ} (hu : 0 ≤ u ∧ u ≤ 1/2)
    (hη : 0 ≤ η ∧ η ≤ 2/3) (x : Mask A) (s : J → Bool) :
    0 ≤ shifted (D := D) j u η x s ∧ shifted (D := D) j u η x s ≤ 1 := by
  have h0 : 0 ≤ η*u := mul_nonneg hη.1 hu.1
  have h1 := mul_le_mul_of_nonneg_right hη.2 hu.1
  unfold shifted
  split <;> constructor <;> linarith

theorem shifted_sum (j : J) (u η : ℝ) (x y : Mask A) (s : J → Bool)
    (hx : x (D.value j true) = 0) (hy : y (D.value j true) ≠ 0) :
    shifted (D := D) j u η x s + shifted (D := D) j u η y s = 2*u := by
  rw [shifted,shifted,ite_eq_left hx,ite_eq_right hy]
  ring

end Split
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Split.draw
