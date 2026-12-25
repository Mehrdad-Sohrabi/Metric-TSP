import Reservations.ZeroNextEnvelope
/-!
# §13. The ordinary and special allowance at one shifted slot

For ordinary rows, one exceptional single and one double are paid
separately. At special rows all neighbors are singles and the load
of at least 3/2 pays for the discount on the other neighbors.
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
include reg hh hg

theorem ordinary_shift (h : Higher D j M p) (η : J → ℝ)
    (unique : uniqueExpense Z j M) {b : ℝ} (hb : 5/2 ≤ b)
    (fee : ∀ k r, boundary D k j r → ¬twoSides D M k → cost Z j k r ≤ b)
    (d : 9/4 ≤ (chart Z η).scale j) (d' : (chart Z η).scale j ≤ 5/2) :
    let T := chart Z η
    T.margin j ≤ b + 5/2 - 2 * T.scale j := by
  let T := chart Z η
  let a := fun k => (if expensive Z j M k then b - T.scale j else 0) +
    (if jointAt D j M k then 5/2 - T.scale j else 0)
  have ub := payment_one (expensive Z j M) (sub_nonneg.mpr (d'.trans hb)) unique
  have db := payment_one (jointAt D j M) (sub_nonneg.mpr d')
    (fun k w x y => dual_unique reg hh hg h.top x.2 y.2 x.1 y.1)
  have one (k) : 0 ≤ (if expensive Z j M k then b - T.scale j else 0) :=
    ite_nonneg (sub_nonneg.mpr (d'.trans hb)) le_rfl
  have two (k) : 0 ≤ (if jointAt D j M k then 5/2 - T.scale j else 0) :=
    ite_nonneg (sub_nonneg.mpr d') le_rfl
  have within : T.margin j ≤ 0 * T.burden {j} + ∑ k,a k := by
    apply envelope hh T h.owner a le_rfl (fun k => add_nonneg (one k) (two k))
    intro k r edge
    rw [add_zero]
    unfold a
    by_cases dual : twoSides D M k
    · have side : jointAt D j M k := ⟨dual,adj_symm ⟨_,edge.2.2⟩⟩
      obtain ⟨i,w⟩ := r
      have rev : D.height (remRow D j M (!p)) < D.height (remRow D j M (!(!p))) := by
        rw [Bool.not_not];exact h.low
      rw [ite_eq_left side]
      apply (dual_price reg hh Z h.top rev edge dual).trans
      linarith only [one k]
    by_cases high : 9/4 < cost Z j k r
    · rw [ite_eq_left (show expensive Z j M k from ⟨dual,r,edge,high⟩)]
      linarith only [fee _ _ edge dual,two k]
    exact (not_lt.mp high).trans (d.trans (le_add_of_nonneg_right (add_nonneg (one k) (two k))))
  unfold a at within
  rw [zero_mul,zero_add,sum_add_distrib] at within
  dsimp only
  unfold T at within
  linarith only [within,ub,db]

include ex

theorem special_shift (h : Higher D j M p) (η : J → ℝ)
    (unique : uniqueExpense Z j M) {a b : ℝ} (ab : a ≤ b) (small : a ≤ 3)
    (fee : ∀ k r, boundary D k j r → ¬twoSides D M k → cost Z j k r ≤ b)
    (sp : (seed Z).specialNode j) (d : (chart Z η).scale j = 3)
    (usual : ∀ k r, boundary D k j r → ¬expensive Z j M k → cost Z j k r ≤ a) :
    (chart Z η).margin j ≤ (a-3)*(3/2) + (b-a) := by
  let T := chart Z η
  let f := fun k => if expensive Z j M k then b-a else 0
  have nn : a-3 ≤ 0 := sub_nonpos.mpr small
  have ub := payment_one (expensive Z j M) (sub_nonneg.mpr ab) unique
  have within : T.margin j ≤ (a-3) * T.burden {j} + ∑ k,f k := by
    apply envelope hh T h.owner f nn (fun k => ite_nonneg (sub_nonneg.mpr ab) le_rfl)
    intro k r edge
    have one := special_one_side reg hh hg ex h.top sp (adj_symm ⟨_,edge.2.2⟩)
    unfold f T
    rw [d]
    split
    · linarith only [fee k r edge one]
    next no => linarith only [usual _ _ edge no]
  have same : T.burden {j} = (seed Z).burden {j} := by
    unfold T chart
    exact configure_burden _ _ _ _ _ _ _ (by simp [h.owner])
  rw [same] at within
  exact within.trans (add_le_add
    (mul_le_mul_of_nonpos_left (load_round hh Z h.owner (special_load reg hh hg ex sp)) nn) ub)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.ordinary_shift
#print axioms Reservations.Selection.System.Transfer.ZeroData.special_shift
