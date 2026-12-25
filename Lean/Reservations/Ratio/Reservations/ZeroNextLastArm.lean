import Reservations.ZeroNextLastDouble
/-!
# §13. A lower arm free of the shifted companion

For t=w+b=w′+g the only common nonzero sum of the two pairs
of marks is the upper mark of w. That common possibility has
already been excluded by a seven-point obstruction. The other
choices cannot block both arms at once.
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

theorem add_slot_off (hh : D.Distinct) (W : Arm D j M q) (i : J) (d : Bool) :
    ¬pairForm (D.mark W.u) (D.mark W.t) (D.value i d + remRow D j M q) := by
  rintro (e|e|e)
  · have r := cancel_right e.symm
    have t := congrArg (D.mark W.u + ·) W.eq
    exact slot_add_slot_ne hh _ _ _ _ _ _ (by
      rw [←r,t,←add_assoc,add_comm (D.mark W.u),D.mark_partner] : 
        D.value W.u (!W.a) + D.value W.t W.b = D.value i d)
  · have r := cancel_right e.symm
    have t := congrArg (D.mark W.t + ·) W.eq
    refine slot_add_slot_ne hh W.u W.t i W.a (!W.b) d ?_
    rw [←r,t,add_left_comm,add_comm (D.mark W.t),D.mark_partner]
  have r := cancel_right e.symm
  have t := congrArg (D.mark W.u + D.mark W.t + ·) W.eq
  refine slot_add_slot_ne hh W.u W.t i (!W.a) (!W.b) d ?_
  rw [←r,t,add_add_add_comm,add_comm (D.mark W.u),add_comm (D.mark W.t),D.mark_partner,D.mark_partner]

def clearArm (B : Arm D j M p) (W : Arm D j M (!p)) :=
  ¬pairForm (D.mark W.u) (D.mark W.t) (D.mark B.t + remRow D j M (!p))

theorem find_clear [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (h : Higher D j M p) (B : Arm D j M p)
    (W X : Arm D j M (!p)) (wx : W.t ≠ X.t) :
    clearArm B W ∨ clearArm B X := by
  have clash (W X : Arm D j M (!p)) (wx : W.t ≠ X.t) (bad : ¬ clearArm B W) :
      shiftedPair W (D.mark B.t) := by
    unfold clearArm at bad
    rcases Classical.not_not.mp bad with z|z|z
    · exact (forbid_cross reg hh hg h.top h.low B W X wx
        ((cancel_right z.symm).symm.trans (add_comm _ _))).elim
    · refine ⟨W.a,?_⟩
      have t := congrArg (D.mark W.t + ·) W.eq
      rw [←cancel_right z.symm,t,add_left_comm,add_comm (D.mark W.t),D.mark_partner]
    refine ⟨!W.a,?_⟩
    have t := congrArg (D.mark W.u + D.mark W.t + ·) W.eq
    rw [←cancel_right z.symm,t,add_add_add_comm,add_comm (D.mark W.u),add_comm (D.mark W.t),
      D.mark_partner,D.mark_partner]
  by_contra! e
  exact shifted_ne hh W X wx (clash W X wx e.1) (clash X W wx.symm e.2)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.find_clear
