import Reservations.IsoTodayDirect
import Reservations.NeedLocality

/-!
# §13, domination for every subevent of the uncovered pair test

The actual live edges discard still more events. All the 640 estimates
survive those omissions, since this domination ignores the primary tests.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical Signed.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}

theorem digit_iff : ∀ (a p H D : F) (b c : Bool),
    protectedKey (digit a D b) (digit p H c) = true ↔
    protectedPair 100 (10 * digit a D b + digit p H c) := by
  unfold protectedPair
  decide +kernel

theorem eligible_of_pair (bd : Boundary q y i b)
    (hp : ¬D.pairedChild j) (ev : D.PairEventAt x s j y i b)
    (unpaid : ¬(Profile.single q).protectedAt x s)
    (noFull : ¬ (x (D.mark y) = 0 ∧ ∃ M c, D.Top (D.ht M) (D.mark y) ∧
      x (D.mark y + D.value M c) = 0 ∧ x (D.mark M) = 0)) :
    eligible q i b x s := by
  refine ⟨ev.1,ev.2.2.2.1,ev.2.2.2.2.1,ev.2.2.2.2.2,?_,?_⟩
  · rintro ⟨a,c⟩
    exact noFull ⟨ev.2.1,q.k,q.c,bd.sameTop,by rw [map_add,ev.2.1,a,zero_add],c⟩
  apply Bool.eq_false_iff.mpr
  intro hit
  apply unpaid
  rw [Profile.protectedAt,code_single q hp,single_key]
  exact (digit_iff _ _ _ _ _ _).mp hit

theorem smaller_mass (bd : Boundary q y i b)
    (hp : ¬D.pairedChild j) {E : Mask A → (J → Bool) → Prop}
    (h : ∀ x s, E x s → D.PairEventAt x s j y i b ∧ ¬ (Profile.single q).protectedAt x s ∧
      ¬ (x (D.mark y) = 0 ∧ ∃ M c, D.Top (D.ht M) (D.mark y) ∧
      x (D.mark y + D.value M c) = 0 ∧ x (D.mark M) = 0)) :
    2 * D.mean (fun x s => ind (E x s)) ≤ charge q i b := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply D.mean_mono
  intro x s
  apply ind_imp
  intro ev
  obtain ⟨p,o,t⟩ := h x s ev
  exact eligible_of_pair bd hp p o t

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.smaller_mass
