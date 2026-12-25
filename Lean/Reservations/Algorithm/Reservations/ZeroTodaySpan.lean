import Reservations.ZeroTodayObstruct

/-!
# §13. Classifying a blocked crossing

The crossed lower double t + h_w cannot equal any of h_u, h_c,
h_u + h_c. Every remaining failed pairing is therefore a lower
partner slot plus one of the two slots at w.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M c f : J} {p a b : Bool}

theorem sum_top {r : A} (ne : c ≠ f)
    (eq : r = D.value c a + D.value f b) :
    D.Top (D.ht c) r ∨ D.Top (D.ht f) r := by
  rcases lt_or_gt_of_ne (show D.ht c ≠ D.ht f from fun h => ne (D.inj h)) with l|l
  · exact .inr (D.repr_top _ _ l (eq.trans (add_comm _ _)))
  exact .inl (D.repr_top _ _ l eq)

theorem sum_top_owner {r : A} {w : J} (ne : c ≠ f)
    (eq : r = D.value c a + D.value f b) (top : D.Top (D.ht w) r) : c=w ∨ f=w := by
  rcases sum_top ne eq with h|h
  · exact .inl (D.inj (D.unique_top h top))
  exact .inr (D.inj (D.unique_top h top))

theorem alt_mark (hh : D.Distinct) (B C : Arm D j M p) (bc : B.t ≠ C.t) :
    D.mark B.u + D.mark B.t = D.value B.t (!B.b) + D.value C.t C.b := by
  rw [double_mark hh B C bc,add_right_comm,D.mark_partner]

theorem common_off [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (h : Higher D j M p) (ok : ¬fault D j M p)
    (ns : ¬starShape D j) (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) :
    ¬pairForm (D.mark B.u) (D.mark B.t) (remRow D j M (!p) + D.mark W.u) := by
  have pivot := top_add_below (arm_top W) (D.mark_lower W.u)
  rintro (e|e|e)
  · have t := sum_top_owner bc (e.trans (double_mark hh B C bc)) pivot
    have eq := cancel_right e.symm
    rcases t with z|z
    · apply ok
      exact ⟨B,.inr (.inl (by rw [z];exact eq.symm))⟩
    apply ok
    exact ⟨C,.inr (.inl (by rw [C.same_top B,z];exact eq.symm))⟩
  · exact forbid_cross reg hh hg h.top h.low B W X wx e.symm
  have t := sum_top_owner bc (e.trans (alt_mark hh B C bc)) pivot
  have eq := cancel_right e.symm
  rcases t with z|z
  · apply not_upper_mark reg hh h.top h.no h.high B
    rw [←eq,z,add_assoc,double_zero,add_zero]
  apply ns
  refine crossed_star reg hh h B C bc ?_
  rw [←eq,z,add_assoc]

def shiftedPair (W : Arm D j M p) (r : A) :=
  ∃ a, r = D.value W.u a + D.value W.t (!W.b)

theorem shifted_top {W : Arm D j M p} {r : A} (e : shiftedPair W r) :
    D.Top (D.ht W.u) r := by
  obtain ⟨a,h⟩ := e
  exact D.repr_top _ _ W.lt h

theorem shift_failure [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (h : Higher D j M p) (ok : ¬fault D j M p)
    (ns : ¬starShape D j) (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) (bad : ¬possibleAcross B W) :
    ∃ v,pairForm (D.mark B.u) (D.mark B.t) v ∧ shiftedPair W v := by
  obtain ⟨v,k,z⟩ := blocked_cross reg hh h ok B W bad
  refine ⟨v,k,?_⟩
  rcases z with z|z|z
  · apply (common_off reg hh hg h ok ns B C W X bc wx).elim
    rw [←z,add_left_comm,double_zero,add_zero]
    exact k
  · refine ⟨W.a,?_⟩
    have eq := (cancel_right z.symm).symm
    have rel := congrArg (D.mark W.t + ·) W.eq
    exact eq.trans (rel.trans (by rw [add_left_comm,add_comm (D.mark _),D.mark_partner]))
  refine ⟨!W.a,?_⟩
  have r := (cancel_right z.symm).symm
  have rel := congrArg (D.mark W.u + D.mark W.t + ·) W.eq
  exact r.trans (rel.trans (by rw [add_add_add_comm,add_comm (D.mark W.u),add_comm (D.mark W.t),
    D.mark_partner,D.mark_partner]))

theorem shifted_ne (hh : D.Distinct) (W X : Arm D j M p) (wx : W.t ≠ X.t)
    {r : A} (a : shiftedPair W r) (b : shiftedPair X r) : False := by
  obtain ⟨l,u⟩ := a
  obtain ⟨m,v⟩ := b
  have eq := u.symm.trans v
  rw [X.same_top W] at eq
  by_cases same : m = l
  · rw [same] at eq
    exact wx (D.slot_unique hh (add_left_cancel eq)).1
  rw [bool_neP same] at eq
  have diff := star_mark (rfl : D.value W.u l + D.value W.t (!W.b) = _) eq
  rw [double_mark hh W X wx] at diff
  have marks : D.mark W.t + D.mark X.t = 0 := by
    rw [←D.partner W.t W.b,←D.partner X.t X.b,add_add_add_comm,diff,double_zero]
  exact wx (hh.inj (add_right_cancel (marks.trans (double_zero _).symm)))

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.shift_failure
