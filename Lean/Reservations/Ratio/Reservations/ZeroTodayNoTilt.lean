import Reservations.ZeroTodayCorner

/-!
# §13. A shifted lower pair cannot equal the higher mark

The direct orientation would remove a ticket or give H*. In the
other orientation, project away v and the top slot paired with the
indirect companion. The two projected marks give a forbidden corner.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M : J} {p : Bool}
    [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ)
include reg hh hg

theorem indirect_ban (h : Higher D j M p)
    (C : Arm D j M p) (W X : Arm D j M (!p)) (wx : W.t ≠ X.t) :
    D.mark W.t ≠ D.value C.t C.b + D.value X.t X.b := by
  intro eq
  let d := fun z => if z = M then !p else C.a
  let n := D.ht W.u
  let π := D.iso_project d n
  have mt := arm_lt h.top W
  have ut := arm_lt h.top C
  have wu := ordered_lower reg hh h.low C W
  have dist := ht_ne ut
  have shifted : D.value C.t C.b = D.value W.t W.b + D.value X.t X.b + D.value W.t (!W.b) := by
    have e := (cancel_right eq).symm
    rw [←D.partner W.t W.b,add_right_comm] at e
    exact e
  have cl : D.Below n (D.value C.t C.b) := by
    rw [shifted,←double_mark hh W X wx]
    exact D.below_add (D.mark_lower W.u) (value_below_of_lt _ W.lt)
  have s : π (D.value M (!p)) = 0 := by simpa [d,π,n] using D.iso_project_kill d mt
  have u : π (D.value C.u C.a) = 0 := by simpa [d,π,n,dist] using D.iso_project_kill d wu
  have r : π (remRow D j M p) = D.value C.t C.b := by
    have a := congrArg π C.eq
    rw [map_add,u,zero_add] at a
    exact a.trans (D.iso_project_fix d (fun _ e => cl _ ((Nat.le_succ _).trans e)))
  have t : π (remRow D j M (!p)) = remRow D j M (!p) := D.iso_project_fix d (arm_top W).1
  apply second_corner hg hh W X wx (d:=d)
  · apply projected_mark (mt.trans (D.lower_top h.top (D.mark_lower j)))
    have t' : π (D.mark j + D.value M (!p)) = remRow D j M (!p) := t
    rw [map_add,s,add_zero] at t'
    exact t'
  · rw [←shifted]
    exact D.iso_slot_present d (D.lower_top (D.top C.t C.b) cl).le _
  apply projected_mark mt
  change π (D.mark M) = _
  have e := congrArg π (rem_sum D j M p)
  rw [map_add,r,t,shifted] at e
  refine e.symm.trans ?_
  have rel := congrArg (D.value W.t W.b + D.value X.t X.b + D.value W.t (!W.b) + ·) W.eq
  refine rel.trans ?_
  rw [add_comm (D.value W.u _),←add_assoc,add_right_comm _ (D.value W.t (!W.b)),
      add_right_comm (D.value W.t W.b),double_zero,zero_add,add_right_comm]

theorem shifted_upper (h : Higher D j M p) (ok : ¬fault D j M p) (ns : ¬starShape D j)
    (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) (same : B.t = W.u)
    (bad : shiftedPair W (D.mark B.u)) : False := by
  have z : shiftedPair W (D.value C.t C.b + D.value W.u B.b) := by
    have eq := double_mark hh B C bc
    rw [same,add_comm] at eq
    rw [←eq]
    exact bad
  have eq := (shifted_alternative hh W X wx _ _ z).resolve_right
    (indirect_ban reg hh hg h C W X wx)
  have cw := (D.slot_unique hh eq).1
  have du : D.mark B.u = D.value W.u B.b + D.value W.t (!W.b) := by
    rw [double_mark hh B C bc,same,eq]
  by_cases bit : B.b = W.a
  · apply ok
    refine ⟨C,.inr (.inl ?_)⟩
    rw [C.same_top B,cw,du,bit,add_assoc,D.mark_partner,Bool.not_not]
    exact W.eq
  apply ns
  refine crossed_star reg hh h B C bc ?_
  rw [same,cw,du,bool_neP bit,add_add_add_comm,D.mark_partner,D.mark_partner,Bool.not_not,Bool.not_not]
  exact W.eq

theorem forbid_upper_tilt (h : Higher D j M p) (ok : ¬fault D j M p) (ns : ¬starShape D j)
    (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) : ¬shiftedPair W (D.mark B.u) := by
  intro bad
  rcases sum_top_owner bc (double_mark hh B C bc) (shifted_top bad) with e|e
  · exact shifted_upper reg hh hg h ok ns B C W X bc wx e bad
  exact shifted_upper reg hh hg h ok ns C B W X bc.symm wx e (by rw [C.same_top B];exact bad)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.forbid_upper_tilt
