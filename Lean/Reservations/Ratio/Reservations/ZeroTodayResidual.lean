import Reservations.ZeroTodayPlanes

/-!
# §13. Remaining cases for the marked zero-owner price table

All ordinary and special prices have been discharged unless one of
three geometric events occurs. The first two fields concern only
higher triples with an exceptional dependence or a double H*.
The final field is a pure rate test. It needs no allocation data.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M : J} {p : Bool}

structure Higher (D : System I J A) (j M : J) (p : Bool) : Prop where
  owner : zeroOwner D j
  inc : incident D j
  top : D.Top (D.ht M) (D.mark j)
  high : 1/4 < tripleRate D j
  no : ¬complementary D j
  low : D.height (remRow D j M (!p)) < D.height (remRow D j M p)

def budgetAt (Z : D.Family) (j : J) :=
  let T := chart Z (fun _ => 0)
  8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8

def maskCycle (B C : Arm D j M p) (W X : Arm D j M (!p)) :=
    possibleAbove B C ∧
      (possibleAcross B W ∧ possibleAcross C X ∨ possibleAcross B X ∧ possibleAcross C W)

structure PriceResidue (Z : D.Family) : Prop where
  star : ∀ j M p,Higher D j M p → band D j = .star → budgetAt Z j
  shifted : ∀ j M p,Higher D j M p → band D j ≠ .star → fault D j M p → budgetAt Z j
  unmatched : ∀ j M p,Higher D j M p → band D j ≠ .star → ¬fault D j M p →
    ∀ (B C : Arm D j M p) (W X : Arm D j M (!p)),B.t ≠ C.t → W.t ≠ X.t →
      ¬maskCycle B C W X → tripleRate D j ≤ 13/32

theorem high_rate (reg : D.Regular) (hh : D.Distinct) (res : PriceResidue Z)
    (h : Higher D j M p) (ns : band D j ≠ .star) (ok : ¬fault D j M p) :
    tripleRate D j ≤ 13/32 := by
  have dbl (a : Bool) : twice D (remRow D j M a) ∨ tripleRate D j ≤ 13/32 := by
    by_cases d : twice D (remRow D j M a)
    · exact .inl d
    exact .inr ((rate_three reg hh h.top h.no d).trans (by norm_num))
  rcases dbl p with a|a
  swap
  · exact a
  rcases dbl (!p) with b|b
  swap
  · exact b
  obtain ⟨B,C,bc⟩ := double_arms hh a
  obtain ⟨W,X,wx⟩ := double_arms hh b
  by_cases e : maskCycle B C W X
  · exact mask_rate reg hh h.top h.no h.low B C W X bc wx e.1 e.2
  exact res.unmatched _ _ _ h ns ok B C W X bc wx e

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg ex

theorem different_of_residue (res : PriceResidue Z) : DifferentRows Z := by
  intro j M p z inc top high no low _ _ _
  have h : Higher D j M p := ⟨z,inc,top,high,no,low⟩
  by_cases star : band D j = .star
  · exact res.star _ _ _ h star
  by_cases bad : fault D j M p
  · exact res.shifted _ _ _ h star bad
  exact simple_price reg hh hg ex Z _ z no high (high_rate reg hh res h star bad) star top low
    (good_single reg hh ex top no high low bad)

theorem tests_of_residue (res : PriceResidue Z) : LocalTests Z :=
  tests_of_different reg hh hg ex (different_of_residue reg hh hg ex res)

theorem from_residue (res : PriceResidue Z) :
    ∃ T : ZeroData Z, T.Local ∧ T.Ready ∧ T.Edges ∧ T.Small :=
  from_different reg hh hg ex (different_of_residue reg hh hg ex res)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.tests_of_residue
#print axioms Reservations.Selection.System.Transfer.ZeroData.from_residue
