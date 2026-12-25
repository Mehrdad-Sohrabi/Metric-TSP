import Reservations.ZeroNextUpper
/-!
# §13. The second slot in a shift by both marks

Writing the higher sum as u+c=u′+f, the other sum is c′+f.
A positive singleton at c therefore forces the nonvanishing of the
f-mark whenever both top orientations are uncovered.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

theorem both_tail (hh : D.Distinct) {B : Arm D j M p} (s : bothShift B)
    (C : Arm D j M p) (bc : B.t ≠ C.t) :
    remRow D j M (!p) = D.value B.t (!B.b) + D.value C.t C.b :=
  Eq.trans s (alt_mark hh B C bc)

theorem inactive_lower (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) {B : Arm D j M p} (s : bothShift B) (k : J) (Z : D.Family) :
    cost Z j k (lowerSlot B) ≤ 11/4 := by
  obtain ⟨C,bc⟩ := extra_arm hh B (inactive_data reg hh h (B:=B) (.inr s)).2.1
  have tail := both_tail hh s C bc
  have lt := arm_lt h.top B
  have fl : D.ht C.t < D.ht B.u := C.lt.trans_eq (congrArg D.ht (C.same_top B))
  have v : D.Below (D.ht B.u) (D.mark C.t) := fun _ e => D.mark_lower _ _ (fl.le.trans e)
  have off : outside_two (remRow D j M p + D.mark C.t) (D.value B.t B.b) (D.mark B.t) :=
    high_row_off (top_add_below (arm_top B) v) (value_below_of_lt _ B.lt)
      (fun _ e => D.mark_lower _ _ (B.lt.le.trans e))
  have off' : outside_two (remRow D j M (!p) + D.mark C.t) (D.value B.t B.b) (D.mark B.t) := by
    rw [tail,add_assoc,D.mark_partner]
    apply repr_off hh
    · exact D.repr_pair (fun e => bc (D.inj e)) _ _
    intro e
    have z := cancel_left e
    rw [add_comm,D.mark_partner] at z
    exact bc (D.slot_unique hh z).1
  apply (cost_upper Z k B.t B.b h.owner).trans
  apply cost_flipped reg hh h.top (B.lt.trans lt) (fun _ e => v _ (lt.le.trans e)) off off'
  intro x t a b m z
  exact not_pair a b m (ht_ne (B.lt.trans lt)).symm (ht_ne (fl.trans lt)).symm bc tail
    ⟨a.1.2.2.2.1,z⟩

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.inactive_lower
