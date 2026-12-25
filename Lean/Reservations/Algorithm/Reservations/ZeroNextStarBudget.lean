import Reservations.ZeroNextStarMask

/-!
# §13. Verification of the H* row

The two lower tests overlap, as do the higher ticket using c and
the extra lower ticket using c. Each intersection is at least 1/64.
Thus the triple rate is at most 7/16, exactly the H* allowance.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

theorem shared_nonnegative (B : Arm D j M p) (C : Arm D j M q) : 0 ≤ sharedProb B C := by
  exact (D.E_const 0 0).symm.le.trans (D.ev_mono 0 (by intro; simp) D.n
    (fun x => mul_nonneg (miss_bounds (D.mark j) x).1 (ind_nonneg _)))

theorem lower_shared (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) (B : Arm D j M p) (W X : Arm D j M (!p)) :
    1/64 ≤ sharedProb W X := by
  have lt := ordered_lower reg hh h.low B W
  have eq := congrArg D.ht (X.same_top W)
  apply compatible_side reg
  exact compatible_of_mask h.top B W X (lower_below reg hh h.low B) lt.le (eq.le.trans lt.le)
    (D.test (D.ht W.u)) (by rw [(arm_top W).2];exact one_ne_zero)
    (D.mark_lower _ _ le_rfl) (D.mark_lower _ _ W.lt.le)
    (D.mark_lower _ _ eq.le) (D.mark_lower _ _ (X.lt.le.trans eq.le))

namespace Star
variable (S : Star D j M p) (reg : D.Regular) (hh : D.Distinct)

include S reg hh in
theorem rate_bound (h : Higher D j M p) : tripleRate D j ≤ 7/16 := by
  by_cases dbl : twice D (remRow D j M (!p))
  swap
  · exact (rate_three reg hh h.top h.no dbl).trans (by norm_num)
  obtain ⟨Y,T,diff⟩ := double_arms hh dbl
  obtain ⟨X,wx⟩ : ∃ X : Arm D j M (!p), S.W.t ≠ X.t := by
    by_cases s : S.W.t = Y.t
    · exact ⟨T,s.symm ▸ diff⟩
    exact ⟨Y,s⟩
  have joint := compatible_shared reg (mask_cross h.top S.B X
    (ordered_lower reg hh h.low S.B X) (S.companion_mask hh X wx)) (S.lower_index X)
  linarith only [combine_cycle reg hh h.top h.no h.low S.C S.B S.W X S.ne.symm wx,
    joint, lower_shared reg hh h S.B S.W X,shared_nonnegative S.C S.B,shared_nonnegative S.C S.W]

end Star

theorem star_budget [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
    (h : Higher D j M p) (row : band D j = .star) : budgetAt Z j := by
  obtain ⟨S⟩ := star_arms reg hh h row
  have t := S.rate_bound reg hh h
  let η : J → ℝ := fun _ => 0
  have z := h.owner
  have cap : (chart Z η).room j = 2 := by
    rw [chart_c _ _ z,row]
    simp [Band.cap]
  unfold budgetAt
  dsimp only
  by_cases sp : (seed Z).specialNode j
  · have d : (chart Z η).scale j = 3 := by simp [chart_d,row,Band.scale,sp]
    have save := price_saving hh (chart Z η) z (a:=2) (by rw [d];norm_num) (by
      rintro k ⟨i,b⟩ edge
      exact S.one_cost reg hh hg ex h Z edge
        (special_one_side reg hh hg ex h.top sp (adj_symm ⟨_,edge.2.2⟩)))
    have eq : (chart Z η).burden {j} = (seed Z).burden {j} := by
      unfold chart
      exact configure_burden _ _ _ _ _ _ _ (by simp [z])
    rw [eq,d] at save
    rw [d,cap]
    linarith only [t,save,load_round hh Z z (special_load reg hh hg ex sp)]
  have d : (chart Z η).scale j = 9/4 := by simp [chart_d,row,Band.scale,sp]
  have save := price_saving hh (chart Z η) z (a:=9/4) d.ge (by
    rintro k ⟨i,b⟩ edge
    exact S.all_cost reg hh hg ex h Z edge)
  rw [d] at save
  rw [d,cap]
  linarith only [t,save]

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.star_budget
