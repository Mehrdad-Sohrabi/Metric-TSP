import Reservations.ZeroNextInactive
/-!
# §13. Excess at the upper slot in the inactive cases

An orientation pair surviving at this slot forces the alternative
companion mark to be nonzero. Translating by that mark therefore
saves one quarter relative to the universal price three.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

theorem pair_sum_nz (hh : D.Distinct) {c f : J} (ne : c ≠ f) (b e : Bool) :
    D.value c b + D.value f e ≠ 0 :=
  fun h => ne (D.slot_unique hh (add_right_cancel (h.trans (double_zero _).symm))).1

theorem low_off {v : A} {u : J} (low : D.Below (D.ht u) v)
    (nz : v ≠ 0) (sep : v ≠ D.mark u) (a : Bool) :
    outside_two v (D.value u a) (D.mark u) := by
  apply plane_off
  intro x y e
  rcases D.plane_values u a x y with z|z|⟨b,z⟩
  · exact nz (e.trans z)
  · exact sep (e.trans z)
  have h := D.top u b
  rw [← e.trans z] at h
  exact (lt_irrefl _) (D.lower_top h low)

theorem inactive_upper (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) {B : Arm D j M p} (s : inactive B) (k : J) (Z : D.Family) :
    cost Z j k (upperSlot B) ≤ 11/4 := by
  obtain ⟨C,bc⟩ := extra_arm hh B (inactive_data reg hh h s).2.1
  have lt := arm_lt h.top B
  have fl : D.ht C.t < D.ht B.u := C.lt.trans_eq (congrArg D.ht (C.same_top B))
  have v : D.Below (D.ht B.u) (D.mark C.t) := fun _ e => D.mark_lower _ _ (fl.le.trans e)
  have off : outside_two (remRow D j M p + D.mark C.t) (D.value B.u B.a) (D.mark B.u) := by
    apply repr_off hh
    · exact (off_row_pair C.lt C.eq).2.2.1
    intro eq
    have t := top_add_below (arm_top B) v
    rw [←eq] at t
    exact (lt_irrefl _) (D.lower_top t (D.mark_lower _))
  have common : outside_two (D.mark B.t + D.mark C.t) (D.value B.u B.a) (D.mark B.u) := by
    refine low_off (D.below_add (fun _ e => D.mark_lower _ _ (B.lt.le.trans e)) v)
      (fun e => bc (hh.inj (add_right_cancel (e.trans (double_zero _).symm)))) ?_ _
    intro eq
    have sum : D.value B.t (!B.b) + D.value C.t (!C.b) = 0 := by
      rw [←D.mark_partner,←D.mark_partner,add_add_add_comm,←double_mark hh B C bc,eq,double_zero]
    exact pair_sum_nz hh bc _ _ sum
  have off' : outside_two (remRow D j M (!p) + D.mark C.t) (D.value B.u B.a) (D.mark B.u) := by
    rcases s with s|s
    · unfold firstShift at s
      rw [s];exact common
    unfold bothShift at s
    rw [s,add_assoc,add_comm]
    refine ⟨common.2.2.1,?_,?_,?_⟩
    · rw [add_right_comm]; exact common.2.2.2
    · rw [add_assoc,double_zero,add_zero]; exact common.1
    rw [add_right_comm _ (D.mark B.u),add_assoc _ (D.mark B.u),double_zero,add_zero];exact common.2.1
  apply (cost_upper Z k B.u B.a h.owner).trans
  apply cost_flipped reg hh h.top lt (fun _ e => v _ (lt.le.trans e)) off off'
  intro x t a b m z
  have on : x (D.mark C.u) = 0 := by rw [C.same_top B];exact a.1.2.2.2.1
  have l := arm_lt h.top C
  exact not_pair a b m (ht_ne l).symm (ht_ne (C.lt.trans l)).symm
    (ht_ne C.lt).symm C.eq ⟨on,z⟩

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.inactive_upper
