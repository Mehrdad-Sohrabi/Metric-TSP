import Reservations.ZeroTodayLowPair

/-!
# §13. Ordering the two higher representations in H*

Put c above f in the lower pair of partners. Then any additional
lower representation uses c and a new lower label g.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M : J} {p : Bool}

structure Star (D : System I J A) (j M : J) (p : Bool) where
  B : Arm D j M p
  C : Arm D j M p
  lt : D.ht C.t < D.ht B.t
  tail : remRow D j M (!p) = D.value B.t (!B.b) + D.value C.t (!C.b)

theorem star_arms (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) (row : band D j = .star) : Nonempty (Star D j M p) := by
  have shape : starShape D j := by unfold band at row;split_ifs at row <;> first | contradiction | assumption
  obtain ⟨N,u,c,f,d,a,b,e,lev,lc,lf,s,t,w⟩ := shape
  have nm := D.inj (lev.symm.trans (D.unique_top (D.height_top reg (hh.nz j)) h.top))
  subst N
  have neq : c ≠ f := star_distinct hh lc (star_mark s t)
  have dp : d = p := by
    by_contra no
    rw [bool_neP no] at s w
    rw [Bool.not_not] at w
    have ht := D.unique_top (rem_ge reg hh j M (!p)) (D.repr_top _ _ lc s)
    have lo : D.Below (D.ht u) (remRow D j M p) := by
      change D.Below _ (D.mark j + D.value M p)
      rw [w]
      exact D.below_add (value_below_of_lt _ lc) (value_below_of_lt _ lf)
    exact (h.low.trans (D.lower_top (rem_ge reg hh j M p) lo)).ne ht
  subst d
  let B : Arm D j M p := ⟨u,c,a,b,lc,s⟩
  let C : Arm D j M p := ⟨u,f,!a,e,lf,t⟩
  rcases lt_or_gt_of_ne (show D.ht c ≠ D.ht f from fun x => neq (D.inj x)) with lt|lt
  · exact ⟨C,B,lt,w.trans (add_comm _ _)⟩
  exact ⟨B,C,lt,w⟩

namespace Star
variable (S : Star D j M p)

theorem ne : S.B.t ≠ S.C.t := (ht_ne S.lt).symm

def W : Arm D j M (!p) := ⟨S.B.t,S.C.t,!S.B.b,!S.C.b,S.lt,S.tail⟩

theorem lower_index (X : Arm D j M (!p)) : X.u = S.B.t := X.same_top S.W

theorem upper_index : S.C.u = S.B.u := S.C.same_top S.B

theorem mark (hh : D.Distinct) :
    D.mark S.B.u = D.value S.B.t S.B.b + D.value S.C.t S.C.b :=
  double_mark hh S.B S.C S.ne

theorem opposite (hh : D.Distinct) :
    remRow D j M (!p) = D.mark S.B.u + (D.mark S.B.t + D.mark S.C.t) := by
  rw [S.mark hh,add_add_add_comm,D.mark_partner,D.mark_partner]
  exact S.tail

theorem C_eq (hh : D.Distinct) :
    remRow D j M p = D.value S.B.u (!S.B.a) + D.value S.C.t S.C.b := by
  have e := S.C.eq
  rw [S.upper_index,other_label hh S.B S.C S.ne] at e
  exact e

theorem lowC : D.ht S.C.t < D.ht S.B.u := S.lt.trans S.B.lt

theorem no_both (hh : D.Distinct) (top : D.Top (D.ht M) (D.mark j))
    {x : Mask A} {s : J → Bool} {k i : J} {b : Bool}
    (ev : uncovered D j k i b x s) (ev' : uncovered D j k i b x (flip M s))
    (m : x (D.mark M) = 0) :
    x (D.mark S.B.u) ≠ 0 ∧ x (D.mark S.B.t) ≠ 0 ∧ x (D.mark S.C.t) ≠ 0 := by
  have nz := star_force hh top S.B.lt S.lowC S.B.eq (S.C_eq hh) S.tail ev ev' m
  refine ⟨?_,nz⟩
  intro z
  have hit : x (remRow D j M (!p)) = 0 := by
    rw [S.opposite hh,map_add,map_add,z,zero_add,
      (binary _).resolve_left nz.1,(binary _).resolve_left nz.2,double_zero]
  exact ev.2 (.inl ⟨ev.1.1,M,!p,top,hit,m⟩)

end Star
end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.Star.no_both
