import Reservations.ZeroNextAllowance
/-!
# §13. Completion of the first shift

For the first shift the only costly single uses the upper slot.
The estimate also handles the second shift whenever at most one
of its two possible above-scale single neighbors occurs.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)

theorem inactive_band (reg : D.Regular) (hh : D.Distinct) (h : Higher D j M p)
    {B : Arm D j M p} (s : inactive B) :
    (band D j = .L ∧ tripleRate D j ≤ 5/16) ∨
      (band D j = .B2 ∧ tripleRate D j ≤ 11/32) := by
  obtain ⟨rate,tw,_⟩ := inactive_data reg hh h s
  by_cases low : tripleRate D j ≤ 5/16
  · exact .inl ⟨L_band h.high low h.no,low⟩
  have dbl : doubleHigher D j :=
    ⟨M,p,D.unique_top (D.height_top reg (hh.nz _)) h.top,h.low,tw⟩
  exact .inr ⟨by simp only [band,not_le.mpr h.high,h.no,
    not_lt.mpr (show tripleRate D j ≤ 3/8 by linarith only [rate]),not_lt.mpr rate,
    lt_of_not_ge low,dbl,↓reduceIte],rate⟩

include reg hh hg ex

theorem inactive_budget (h : Higher D j M p) {B : Arm D j M p} (s : inactive B)
    (unique : uniqueExpense Z j M) : budgetAt Z j := by
  have shape := inactive_band reg hh h s
  have fee : ∀ k r,boundary D k j r → ¬twoSides D M k → cost Z j k r ≤ 11/4 := by
    intro k r edge one
    by_cases bad : 9/4 < cost Z j k r
    swap
    · exact (not_lt.mp bad).trans (by norm_num)
    have sh : shiftedArm B := s.elim Or.inl (fun b => .inr (.inl b))
    rcases excess_shift hh reg ex h sh edge one bad with ⟨rfl,_⟩|⟨rfl,t⟩
    · exact inactive_upper reg hh h s k Z
    rcases s with a|a
    · have loc := first_location hh reg ex h a edge one bad
      exact (ht_ne B.lt (congrArg Prod.fst loc)).elim
    exact inactive_lower reg hh h a k Z
  let η : J → ℝ := fun _ => 0
  let T := chart Z η
  unfold budgetAt
  dsimp only
  by_cases sp : (seed Z).specialNode j
  · have d : T.scale j = 3 := by
      rcases shape with a|a <;> simp [T,chart_d,a.1,Band.scale,sp]
    have usual : ∀ k r,boundary D k j r → ¬expensive Z j M k → cost Z j k r ≤ 9/4 := by
      intro k r e ne
      exact le_of_not_gt (fun hi =>
        ne ⟨special_one_side reg hh hg ex h.top sp (adj_symm ⟨_,e.2.2⟩),r,e,hi⟩)
    have due := special_shift reg hh hg ex h η unique (by norm_num : (9:ℝ)/4 ≤ 11/4)
      (by norm_num) fee sp d usual
    rw [show (chart Z η).scale j = 3 from d, chart_c _ _ h.owner]
    rcases shape with ⟨a,t⟩|⟨a,t⟩ <;>
      simp only [a,Band.cap,sp,↓reduceIte,reduceCtorEq] <;> linarith only [due,t]
  have bounds : 9/4 ≤ T.scale j ∧ T.scale j ≤ 5/2 ∧ T.room j = 2 := by
    unfold T
    rw [chart_c _ _ h.owner,chart_d]
    rcases shape with a|a <;> norm_num [a.1,Band.cap,Band.scale,sp]
  have due := ordinary_shift reg hh hg h η unique (by norm_num : (5:ℝ)/2 ≤ 11/4)
    fee bounds.1 bounds.2.1
  dsimp only at due
  rw [show (chart Z η).room j = 2 from bounds.2.2]
  linarith only [due,(inactive_data reg hh h s).1]

theorem first_budget (h : Higher D j M p) {B : Arm D j M p}
    (s : firstShift B) : budgetAt Z j :=
  inactive_budget reg hh hg ex h (B:=B) (.inl s) (expense_at hh
    (fun _ _ edge one bad => first_location hh reg ex h s edge one bad))

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.first_budget
