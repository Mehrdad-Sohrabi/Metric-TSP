import Reservations.ZeroTodayChartBudget
import Reservations.ZeroTodayMatchMasks

/-!
# §13. Where a single coefficient can exceed 9/4

The offending singleton must be on the higher side. If the higher
representation is u + c, a dependence forces the lower residual t
to be one of h_c, h_u + h_c, h_u + c′. Two of these identities
remove a whole triple. The fourth candidate h_u removes the side.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M u c i : J} {p a b d : Bool}

def fault (D : System I J A) (j M : J) (p : Bool) :=
  ∃ B : Arm D j M p,
    remRow D j M (!p) = D.mark B.t ∨
    remRow D j M (!p) = D.mark B.u + D.mark B.t ∨
    remRow D j M (!p) = D.mark B.u + D.value B.t (!B.b)

theorem not_upper_mark (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (high : 1/4 < tripleRate D j) (B : Arm D j M p) :
    remRow D j M (!p) ≠ D.mark B.u := by
  intro eq
  have off (x s) : ¬ panel D j M p x s := by
    rintro ⟨C,t⟩
    have h := t.2.1
    rw [C.same_top B,←eq,←rem_flip,map_add,t.1,add_zero] at h
    exact t.2.2.2.1 h
  have zero : rate D j M p = 0 := by simp [rate,chargeMean,ind,off,D.mean_const]
  linarith only [high,rate_sum top p,zero,rate_double reg hh top no (!p)]

theorem faulty_plane (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (high : 1/4 < tripleRate D j)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (ne : u ≠ c) (side : remRow D j M p = D.value u a + D.value c b)
    (bad : ∃ s t, D.mark M + D.value u (!a) = D.plane c b s t) :
    fault D j M p := by
  obtain ⟨s,t,h⟩ := bad
  have eq : remRow D j M (!p) = D.mark u + (D.value c b + D.plane c b s t) := by
    rw [←rem_flip,side,←h,←D.partner u a]
    have h' : D.value u a + D.value u (!a) +
        (D.value c b + (D.mark M + D.value u (!a))) =
        D.value u a + D.value c b + D.mark M + (D.value u (!a) + D.value u (!a)) := by abel
    rw [h',double_zero,add_zero]
  have not_zero : D.plane c b s t ≠ 0 := by
    intro z
    exact hh.sep _ _ _ (add_right_cancel ((h.trans z).trans (double_zero _).symm))
  rcases lt_or_gt_of_ne (show D.ht c ≠ D.ht u from fun e => ne (D.inj e.symm)) with l|l
  · let B : Arm D j M p := ⟨u,c,a,b,l,side⟩
    refine ⟨B,?_⟩
    rcases D.plane_values c b s t with z|m|⟨d,w⟩
    · exact (not_zero z).elim
    · rw [m,D.mark_partner] at eq
      exact .inr (.inr eq)
    by_cases e : d = b
    · rw [w,e,double_zero,add_zero] at eq
      exact (not_upper_mark reg hh top no high B eq).elim
    rw [w,bool_neP e,D.partner] at eq
    exact .inr (.inl eq)
  let B : Arm D j M p := ⟨c,u,b,a,l,side.trans (add_comm _ _)⟩
  have ban (d : Bool) (e : remRow D j M (!p) = D.mark u + D.value c d) : False := by
    have ht : D.Top (D.ht c) (remRow D j M (!p)) := by
      rw [e,add_comm]
      exact top_add_below (D.top _ _) (fun _ g => D.mark_lower _ _ (l.le.trans g))
    have eq := D.unique_top (rem_ge reg hh _ _ _) ht
    have h' : D.ht c = D.height (remRow D j M p) := arm_height reg hh B
    exact low.ne (eq.trans h')
  refine ⟨B,?_⟩
  rcases D.plane_values c b s t with z|m|⟨d,w⟩
  · exact (not_zero z).elim
  · rw [m,D.mark_partner] at eq
    exact (ban _ eq).elim
  by_cases e : d = b
  · rw [w,e,double_zero,add_zero] at eq
    exact .inl eq
  rw [w,bool_neP e,D.partner,add_comm] at eq
  exact .inr (.inl eq)

theorem good_single (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (high : 1/4 < tripleRate D j)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (ok : ¬fault D j M p) (k : J) (r : J × Bool)
    (edge : boundary D k j r) (one : ¬twoSides D M k) : cost Z j k r ≤ 9/4 := by
  obtain ⟨i,b⟩ := r
  by_contra! pay
  obtain ⟨q,u,a,ne,side,bad⟩ := one_side_price reg hh ex top edge one pay
  by_cases qp : q = p
  · subst q
    exact ok (faulty_plane reg hh top no high low ne side bad)
  rw [bool_neP qp] at side
  exact lower_single_off reg hh (by rw [Bool.not_not];exact low) ne side bad

theorem rate_three (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (one : ¬twice D (remRow D j M p)) : tripleRate D j ≤ 3/8 := by
  linarith only [rate_sum top p,single_bound reg hh top no one,rate_double reg hh top no (!p)]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.good_single
