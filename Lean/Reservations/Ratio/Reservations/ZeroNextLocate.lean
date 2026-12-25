import Reservations.ZeroNextQuiet
/-!
# §13. Which represented prices can exceed 9/4

An excess outside the double neighbor is tied to a specific upper
representation. A shift by the companion mark singles out the upper
slot, and a shift by the partner of the companion singles out the
companion slot. The shift by both marks can involve both slots.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

def firstShift (B : Arm D j M p) := remRow D j M (!p) = D.mark B.t
def bothShift (B : Arm D j M p) := remRow D j M (!p) = D.mark B.u + D.mark B.t
def lastShift (B : Arm D j M p) := remRow D j M (!p) = D.mark B.u + D.value B.t (!B.b)
def shiftedArm (B : Arm D j M p) := firstShift B ∨ bothShift B ∨ lastShift B
def upperSlot (B : Arm D j M p) := (B.u,B.a)
def lowerSlot (B : Arm D j M p) := (B.t,B.b)

theorem excess_location (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (h : Higher D j M p) (edge : boundary D k j (i,d)) (one : ¬twoSides D M k)
    (price : 9/4 < cost Z j k (i,d)) :
    ∃ B : Arm D j M p, ((i,d) = upperSlot B ∧ (firstShift B ∨ bothShift B)) ∨
      ((i,d) = lowerSlot B ∧ (bothShift B ∨ lastShift B)) := by
  obtain ⟨q,u,a,ne,side,bad⟩ := one_side_price reg hh ex h.top edge one price
  have qp : q = p := by
    by_contra n
    rw [bool_neP n] at side
    exact lower_single_off reg hh (by rw [Bool.not_not];exact h.low) ne side bad
  subst q
  obtain ⟨s,t,g⟩ := bad
  have eq : remRow D j M (!p) = D.mark u + (D.value i d + D.plane i d s t) := by
    rw [←rem_flip,side,←g,←D.partner u a]
    have h' : D.value u a + D.value u (!a) +
        (D.value i d + (D.mark M + D.value u (!a))) =
        D.value u a + D.value i d + D.mark M + (D.value u (!a) + D.value u (!a)) := by abel
    rw [h',double_zero,add_zero]
  have nz : D.plane i d s t ≠ 0 := by
    intro z
    exact hh.sep _ _ _ (add_right_cancel ((g.trans z).trans (double_zero _).symm))
  rcases lt_or_gt_of_ne (show D.ht i ≠ D.ht u from fun e => ne (D.inj e.symm)) with l|l
  · let B : Arm D j M p := ⟨u,i,a,d,l,side⟩
    refine ⟨B,.inr ⟨rfl,?_⟩⟩
    rcases D.plane_values i d s t with z|m|⟨b,w⟩
    · exact (nz z).elim
    · rw [m,D.mark_partner] at eq
      exact .inr eq
    by_cases e : b = d
    · rw [w,e,double_zero,add_zero] at eq
      exact (not_upper_mark reg hh h.top h.no h.high B eq).elim
    rw [w,bool_neP e,D.partner] at eq
    exact .inl eq
  let B : Arm D j M p := ⟨i,u,d,a,l,side.trans (add_comm _ _)⟩
  have ban (b : Bool) (e : remRow D j M (!p) = D.mark u + D.value i b) : False := by
    have ht : D.Top (D.ht i) (remRow D j M (!p)) := by
      rw [e,add_comm]
      exact top_add_below (D.top _ _) (fun _ g => D.mark_lower _ _ (l.le.trans g))
    exact h.low.ne ((D.unique_top (rem_ge reg hh _ _ _) ht).trans (arm_height reg hh B))
  refine ⟨B,.inl ⟨rfl,?_⟩⟩
  rcases D.plane_values i d s t with z|m|⟨b,w⟩
  · exact (nz z).elim
  · rw [m,D.mark_partner] at eq
    exact (ban _ eq).elim
  by_cases e : b = d
  · rw [w,e,double_zero,add_zero] at eq
    exact .inl eq
  rw [w,bool_neP e,D.partner,add_comm] at eq
  exact .inr eq

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.excess_location
