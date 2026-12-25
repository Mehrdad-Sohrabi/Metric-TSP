import Reservations.ZeroNextLastSpecial
/-!
# §13. Completion of the zero-owner price estimates

The final single-double case uses the same clear arm twice. Its
intersection with the higher ticket bounds the triple rate by 21/64.
Its availability at the exceptional singleton bounds that price by
23/8. Thus 8·21/64 + 23/8 + 5/2 = 8 in ordinary rows. The special
row uses the two-unit prices on all its other singletons.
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
include reg hh hg ex

theorem last_budget (h : Higher D j M p) {B : Arm D j M p} (s : lastShift B) :
    budgetAt Z j := by
  have t := last_rate reg hh hg h s
  let η : J → ℝ := fun _ => 0
  let T := chart Z η
  have shape : band D j = .B2 ∨ band D j = .B1 ∨ band D j = .L := by
    unfold band
    simp only [not_le.mpr h.high,h.no,
      not_lt.mpr (show tripleRate D j ≤ 3/8 by linarith only [t]),
      not_lt.mpr (show tripleRate D j ≤ 11/32 by linarith only [t]),↓reduceIte]
    split_ifs <;> simp
  change 8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8
  by_cases sp : (seed Z).specialNode j
  · have a : T.scale j = 3 ∧ T.room j ≤ 2 := by
      unfold T
      rw [chart_d,chart_c _ _ h.owner]
      rcases shape with e|e|e <;> norm_num [e,Band.scale,Band.cap,sp]
    have margin : T.margin j ≤ -(5/8) := last_margin reg hh hg ex h s η sp a.1
    rw [a.1]
    linarith only [margin,a.2,t]
  have a : 9/4 ≤ T.scale j ∧ T.scale j ≤ 5/2 ∧ T.room j = 2 := by
    unfold T
    rw [chart_d,chart_c _ _ h.owner]
    rcases shape with e|e|e <;> norm_num [e,Band.scale,Band.cap,sp]
  have u : uniqueExpense Z j M := expense_at hh
    (fun _ _ e one hi => last_location hh reg ex h s e one hi)
  have due : T.margin j ≤ 23/8 + 5/2 - 2 * T.scale j :=
    ordinary_shift reg hh hg h η u (by norm_num : (5:ℝ)/2 ≤ 23/8)
      (fun _ _ e one => last_single reg hh hg ex h s e one) a.1 a.2.1
  rw [a.2.2]
  linarith only [due,t]

theorem shifts_complete (Z : D.Family) : Shifts Z := by
  rintro j M p h _ ⟨B,s|s|s⟩
  · exact first_budget reg hh hg ex h (B:=B) s
  · exact both_budget reg hh hg ex h (B:=B) s
  exact last_budget reg hh hg ex h (B:=B) s

theorem different_complete (Z : D.Family) : DifferentRows Z :=
  different_of_shifts reg hh hg ex (shifts_complete reg hh hg ex Z)

theorem zero_complete (Z : D.Family) : LocalTests Z :=
  tests_of_different reg hh hg ex (different_complete reg hh hg ex Z)

theorem zero_chart_complete (Z : D.Family) :
    ∃ T : ZeroData Z, T.Local ∧ T.Ready ∧ T.Edges ∧ T.Small :=
  from_different reg hh hg ex (different_complete reg hh hg ex Z)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.different_complete
#print axioms Reservations.Selection.System.Transfer.ZeroData.zero_complete
#print axioms Reservations.Selection.System.Transfer.ZeroData.zero_chart_complete
