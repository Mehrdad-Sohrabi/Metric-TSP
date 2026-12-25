import Reservations.ZeroNextLocate
/-!
# §13. Uniqueness of the shifted representation

All above-scale one-sided neighbors come from a single pair of upper
slots. At most one slot can occur unless the opposite sum is exactly
the sum of the two marks of this pair.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

variable {B C : Arm D j M p} (hh : D.Distinct)
include hh

theorem arm_bottom_inj (e : B.t = C.t) : B = C := by
  apply B.unique hh C
  by_contra bad
  have v := C.eq
  rw [C.same_top B,bool_neP (Ne.symm bad)] at v
  exact star_distinct hh B.lt (star_mark B.eq v) e

theorem first_only (a : firstShift B) (s : shiftedArm C) : B = C := by
  unfold firstShift at a
  rcases s with x|x|x
  · exact arm_bottom_inj hh (hh.inj (a.symm.trans x))
  · unfold bothShift at x
    by_contra e
    have d : C.t ≠ B.t := fun i => e (arm_bottom_inj hh i.symm)
    rw [alt_mark hh C B d] at x
    have y := cancel_right (a.symm.trans x)
    rw [add_comm,D.mark_partner] at y
    exact d (D.slot_unique hh y.symm).1
  unfold lastShift at x
  by_contra e
  have d : C.t ≠ B.t := fun i => e (arm_bottom_inj hh i.symm)
  rw [double_mark hh C B d,add_right_comm,D.partner] at x
  have y := cancel_right (a.symm.trans x)
  rw [add_comm,D.mark_partner] at y
  exact hh.sep _ _ _ y.symm

theorem shifted_unique (a : shiftedArm B) (s : shiftedArm C) : B = C := by
  rcases a with t|t|t
  · exact first_only hh t s
  · unfold bothShift at t
    rcases s with u|u|u
    · exact (first_only hh u (.inr (.inl t))).symm
    · unfold bothShift at u
      rw [C.same_top B] at u
      exact arm_bottom_inj hh (hh.inj (add_left_cancel (t.symm.trans u)))
    unfold lastShift at u
    rw [C.same_top B] at u
    exact (hh.sep _ _ _ (add_left_cancel (t.symm.trans u))).elim
  unfold lastShift at t
  rcases s with u|u|u
  · exact (first_only hh u (.inr (.inr t))).symm
  · unfold bothShift at u
    rw [C.same_top B] at u
    exact (hh.sep _ _ _ (add_left_cancel (u.symm.trans t))).elim
  unfold lastShift at u
  rw [C.same_top B] at u
  exact arm_bottom_inj hh (D.slot_unique hh (add_left_cancel (t.symm.trans u))).1

theorem excess_shift (reg : D.Regular) (ex : TopExclusion D)
    (h : Higher D j M p) (s : shiftedArm B) {r : J × Bool} (edge : boundary D k j r)
    (one : ¬twoSides D M k) (price : 9/4 < cost Z j k r) :
    (r = upperSlot B ∧ (firstShift B ∨ bothShift B)) ∨
      (r = lowerSlot B ∧ (bothShift B ∨ lastShift B)) := by
  obtain ⟨i,d⟩ := r
  obtain ⟨C,x⟩ := excess_location reg hh ex h edge one price
  have t : shiftedArm C := by unfold shiftedArm; tauto
  rw [shifted_unique hh s t]
  exact x

theorem first_location (reg : D.Regular) (ex : TopExclusion D)
    (h : Higher D j M p) (s : firstShift B) {r : J × Bool} (edge : boundary D k j r)
    (one : ¬twoSides D M k) (price : 9/4 < cost Z j k r) : r = upperSlot B := by
  rcases excess_shift hh reg ex h (.inl s) edge one price with z|⟨_,u|u⟩
  · exact z.1
  · exact (hh.nz _ (add_right_cancel (show D.mark B.u + D.mark B.t = 0 + D.mark B.t by
      rw [zero_add];exact Eq.trans (Eq.symm u) s))).elim
  have e := Eq.trans (Eq.symm s) u
  have f := cancel_right e
  rw [add_comm,D.mark_partner] at f
  exact (hh.sep _ _ _ f.symm).elim

theorem last_location (reg : D.Regular) (ex : TopExclusion D)
    (h : Higher D j M p) (s : lastShift B) {r : J × Bool} (edge : boundary D k j r)
    (one : ¬twoSides D M k) (price : 9/4 < cost Z j k r) : r = lowerSlot B := by
  rcases excess_shift hh reg ex h (.inr (.inr s)) edge one price with ⟨_,u|u⟩|z
  · have f := cancel_right (Eq.trans (Eq.symm u) s)
    rw [add_comm,D.mark_partner] at f
    exact (hh.sep _ _ _ f.symm).elim
  · exact (hh.sep _ _ _ (add_left_cancel (Eq.trans (Eq.symm u) s))).elim
  exact z.1

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.shifted_unique
