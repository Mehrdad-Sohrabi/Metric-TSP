import Reservations.ZeroTodayDifferent
import Reservations.ZeroTodayDoublePrice

/-!
# §13. Price budgets for different heights

The whole numerical table outside E and H* follows from the 13/32
ceiling and the 9/4 single-neighbor test. For a two-sided neighbor
the lower arm gives 5/2 directly. Its presence changes the scale in H.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical Paths
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {d b p : Bool}

theorem has_double_side (Z : D.Family) (hh : D.Distinct)
    (adj' : adj D j k) (dual : twoSides D M k) : doubleSide D j := by
  obtain ⟨P,_⟩ := dual_profile hh Z dual
  exact ⟨k,adj',P.i,P.k,P.l,P.d,P.b,P.c,P.lt,P.lt',P.left,P.right⟩

theorem nonspecial_budget (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (no : ¬complementary D j) (high : 1/4 < tripleRate D j)
    (rate : tripleRate D j ≤ 13/32) (ns : band D j ≠ .star)
    (ordinary : ¬ (seed Z).specialNode j) :
    let T := chart Z η
    9/4 ≤ T.scale j ∧
      8 * tripleRate D j + T.scale j * T.room j +
        (if doubleSide D j then 5/2 - T.scale j else 0) ≤ 8 ∧ T.scale j ≤ 5/2 := by
  dsimp only
  rw [chart_d,chart_c _ _ z]
  unfold band at ns ⊢
  simp only [no,not_le.mpr high,↓reduceIte] at ns ⊢
  split_ifs at ns ⊢ <;> try contradiction
  all_goals simp only [Band.scale,Band.cap,ordinary,↓reduceIte,reduceCtorEq]
  all_goals (try split_ifs) <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem special_budget (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (no : ¬complementary D j) (high : 1/4 < tripleRate D j)
    (rate : tripleRate D j ≤ 13/32) (ns : band D j ≠ .star)
    (special : (seed Z).specialNode j) :
    let T := chart Z η
    T.scale j = 3 ∧ 8 * tripleRate D j + T.scale j * T.room j - 9/8 ≤ 8 := by
  dsimp only
  rw [chart_d,chart_c _ _ z]
  unfold band at ns ⊢
  simp only [no,not_le.mpr high,↓reduceIte] at ns ⊢
  split_ifs at ns ⊢ <;> try contradiction
  all_goals simp only [Band.scale,Band.cap,special,↓reduceIte,reduceCtorEq,true_and]
  all_goals linarith

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg

theorem ordinary_price (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (no : ¬complementary D j) (high : 1/4 < tripleRate D j)
    (rate : tripleRate D j ≤ 13/32) (ns : band D j ≠ .star)
    (ordinary : ¬ (seed Z).specialNode j)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (single : ∀ k r,boundary D k j r → ¬twoSides D M k → cost Z j k r ≤ 9/4) :
    let T := chart Z η
    8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8 := by
  obtain ⟨d,h,le⟩ := nonspecial_budget Z η z no high rate ns ordinary
  let T := chart Z η
  let x : ℝ := if doubleSide D j then 5/2 - T.scale j else 0
  have nn : 0 ≤ x := by unfold x; split;exact sub_nonneg.mpr le; exact le_rfl
  refine le_trans (add_le_add_right ?_ _) h
  apply margin_exception hh T (twoSides D M) nn
    (fun _ _ => dual_unique reg hh hg top) (fun k r e one => (single k r e one).trans d)
  rintro k ⟨i,b⟩ edge both
  have u := has_double_side Z hh (adj_symm ⟨_,edge.2.2⟩) both
  have rev : D.height (remRow D j M (!p)) < D.height (remRow D j M (!(!p))) := by
    rw [Bool.not_not];exact low
  unfold x
  rw [ite_eq_left u,add_sub_cancel]
  exact dual_price reg hh Z top rev edge both

include ex
theorem simple_price (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (no : ¬complementary D j) (high : 1/4 < tripleRate D j)
    (rate : tripleRate D j ≤ 13/32) (ns : band D j ≠ .star)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (single : ∀ k r,boundary D k j r → ¬twoSides D M k → cost Z j k r ≤ 9/4) :
    let T := chart Z η
    8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8 := by
  by_cases sp : (seed Z).specialNode j
  swap
  · exact ordinary_price reg hh hg Z η z no high rate ns sp top low single
  obtain ⟨d,cut⟩ := special_budget Z η z no high rate ns sp
  have save := price_saving hh (chart Z η) z (a:=9/4) (by rw [d];norm_num)
    (fun k r h => single k r h (special_one_side reg hh hg ex top sp (adj_symm ⟨r,h.2.2⟩)))
  have eq : (chart Z η).burden {j} = (seed Z).burden {j} := by
    unfold chart
    exact configure_burden _ _ _ _ _ _ _ (by simp [z])
  rw [d,eq] at save
  dsimp only
  linarith only [save,cut,load_round hh Z z (special_load reg hh hg ex sp)]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.simple_price
