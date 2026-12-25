import Reservations.ZeroNextLastArm
/-!
# §13. Two mask witnesses on the same lower arm

For the triple intersection take the mark of u and the mark of c
to zero. For the singleton rebate replace the mark of u by the
slot c. The clear arm permits both choices.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

variable {B : Arm D j M p} {W X : Arm D j M (!p)}

theorem last_translate (s : lastShift B) :
    D.mark B.u + remRow D j M (!p) = D.value B.t (!B.b) := by
  unfold lastShift at s
  exact (add_comm _ _).trans (cancel_left s)

theorem last_ne (hh : D.Distinct) (s : lastShift B) :
    remRow D j M (!p) ≠ D.mark B.t := by
  intro e
  have r := last_translate s
  rw [e] at r
  have t := cancel_right r.symm
  rw [D.mark_partner] at t
  exact hh.sep _ _ _ t.symm

theorem no_slot_pair (hh : D.Distinct) (W X : Arm D j M q) (wx : W.t ≠ X.t)
    (i : J) (d : Bool) :
    ¬pairForm (D.mark W.u) (D.mark W.t) (D.value i d) := by
  rintro (h|h|h)
  · exact hh.sep _ _ _ h.symm
  · exact hh.sep _ _ _ h.symm
  exact slot_add_slot_ne hh _ _ _ _ _ _ ((alt_mark hh W X wx).symm.trans h.symm)

theorem clear_cross (hh : D.Distinct) (s : lastShift B) (ok : clearArm B W)
    (X : Arm D j M (!p)) (wx : W.t ≠ X.t) : possibleAcross B W := by
  have bad : ¬pairForm (D.mark B.u) (D.mark B.t) (remRow D j M (!p)) := by
    rintro (a|a|a)
    · have r := last_translate s
      rw [a,double_zero] at r
      exact D.slot_ne _ _ r.symm
    · exact last_ne hh s a
    exact hh.sep _ _ _ (add_left_cancel (Eq.trans a.symm s))
  by_contra no
  obtain ⟨v,y,z⟩ := blocked (side_nz W) bad (lower_pair_off W) no
  rcases y with y|y|y
  · rw [y,last_translate s] at z
    exact no_slot_pair hh W X wx _ _ z
  · rw [y] at z
    exact ok z
  rw [y,add_right_comm,last_translate s,D.mark_partner] at z
  exact no_slot_pair hh W X wx _ _ z

theorem clear_mask (hh : D.Distinct) (s : lastShift B) (ok : clearArm B W) :
    ∃ x : Mask A, x (remRow D j M (!p)) ≠ 0 ∧
      x (D.value B.t B.b) = 0 ∧ x (D.mark B.t) = 0 ∧ x (D.mark W.u) = 0 ∧ x (D.mark W.t) = 0 := by
  have bad : ¬pairForm (D.value B.t B.b) (D.mark B.t) (remRow D j M (!p)) := by
    have ns (b : Bool) (e : remRow D j M (!p) = D.value B.t b) : False :=
      slot_add_slot_ne hh _ _ _ _ _ _ (W.eq.symm.trans e)
    rintro (a|a|a)
    · exact ns _ a
    · exact last_ne hh s a
    rw [D.mark_partner] at a
    exact ns _ a
  by_contra no
  obtain ⟨v,y,z⟩ := blocked (side_nz W) bad (lower_pair_off W) no
  rcases y with y|y|y
  · rw [y] at z
    exact add_slot_off hh W _ _ z
  · rw [y] at z
    exact ok z
  rw [y,D.mark_partner] at z
  exact add_slot_off hh W _ _ z

theorem clear_available (reg : D.Regular) (hh : D.Distinct) (h : Higher D j M p)
    (s : lastShift B) (ok : clearArm B W) :
    ∃ x, availableOn B.t B.b W x := by
  obtain ⟨x,on,c,m,u,t⟩ := clear_mask hh s ok
  obtain ⟨y,hj,hm,_,hit,keep⟩ := extend_pivots h.top (arm_top B)
    (lower_below reg hh h.low B) x on
  have off {k} (l : D.ht k ≤ D.ht B.u) : y (D.mark k) = x (D.mark k) :=
    keep _ (fun _ e => D.mark_lower _ _ (l.trans e))
  have wu := ordered_lower reg hh h.low B W
  exact ⟨y,hj,(keep _ (value_below_of_lt _ B.lt)).trans c,(off B.lt.le).trans m,
    hm,(off wu.le).trans u,(off (W.lt.trans wu).le).trans t,hit⟩

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.clear_available
#print axioms Reservations.Selection.System.Transfer.ZeroData.clear_cross
