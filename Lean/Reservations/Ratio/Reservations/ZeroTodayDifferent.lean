import Reservations.ZeroTodayEqualChart

/-!
# §13. The residual type-zero table

All equal-height, complementary, base, and fewer-than-three-representation
cases have been handled. A remaining owner has a higher represented sum
and a lower represented sum, with at least one of them double.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family}

def DifferentRows (Z : D.Family) : Prop :=
  ∀ j M p,zeroOwner D j → incident D j → D.Top (D.ht M) (D.mark j) →
    1/4 < tripleRate D j → ¬ complementary D j →
    D.height (remRow D j M (!p)) < D.height (remRow D j M p) →
    D.Represented (remRow D j M p) → D.Represented (remRow D j M (!p)) →
    (twice D (remRow D j M p) ∨ twice D (remRow D j M (!p))) →
    let T := chart Z (fun _ => 0)
    8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg ex

theorem high_of_different (h : DifferentRows Z) : (chart Z (fun _ => 0)).Positive := by
  intro j z inc high
  obtain ⟨M,top⟩ := top_exists reg hh z
  by_cases comp : complementary D j
  · have row : band D j = .E := by rw [band,ite_eq_right (not_le.mpr high),ite_eq_left comp]
    exact E_chart reg hh hg Z _ z row (special_load reg hh hg ex)
  have away (p : Bool) (lt : D.height (remRow D j M (!p)) < D.height (remRow D j M p)) :=
    h j M p z inc top high comp lt (high_arms reg hh top comp high p).1
      (high_arms reg hh top comp high (!p)).1 (high_arms reg hh top comp high p).2
  rcases lt_trichotomy (D.height (remRow D j M false)) (D.height (remRow D j M true))
    with l|same|g
  · exact away true l
  · exact equal_chart reg hh ex top z high comp same Z _ (cap_three reg hh Z z)
      (fun _ _ => dual_unique reg hh hg top)
      (fun hit _ => special_one_side reg hh hg ex top hit)
      (special_load reg hh hg ex)
  exact away false g

theorem tests_of_different (h : DifferentRows Z) : LocalTests Z :=
  tests_of_high reg hh hg ex (high_of_different reg hh hg ex h)

theorem from_different (h : DifferentRows Z) :
    ∃ T : ZeroData Z, T.Local ∧ T.Ready ∧ T.Edges ∧ T.Small :=
  from_checks reg hh hg ex ((tests_of_different reg hh hg ex h).checks reg hh)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.high_of_different
#print axioms Reservations.Selection.System.Transfer.ZeroData.tests_of_different
#print axioms Reservations.Selection.System.Transfer.ZeroData.from_different
