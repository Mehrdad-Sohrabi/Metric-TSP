import Reservations.MeanLowerZero

/-!
# The mean bounds of (donor:means) in the case `l < m`, for every lower donor

Draft 7614–7620. If the upper donor's mark has its top above the lower donor's index
(`D.Top m (D.mark q.k)`, `D.ht q.i < m`), both fields of `MeanBounds` hold at the type-one owner
`j` for every bonus pair `α ≤ 64`, `β ≤ 56`, whatever the lower donor's profile:
* type zero (layout `000`): `E(S | J_C), E(S | J_B) ≥ 1/2` (`means_zero_lower`; needs readable at
  their owner's level, `NeedsReadable`);
* singly represented (layouts `100`, `200`): `E(S | J_C) ≥ 1/4`, `E(S | J_B) ≥ 7/32`;
* doubly represented (layouts `31x`, `32x`, `33x`): `E(S | J_C) ≥ 3/8`, `E(S | J_B) ≥ 7/32`.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- **Both mean bounds when the lower donor is free (`l < m`).** -/
theorem meanBounds_lower_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  cases hp : Z q.i with
  | empty no =>
    have h0 : number (Z q.i).code = 0 := by rw [hp]; rfl
    exact means_zero_lower reg hh Z w hw q hpc h0 top hm (by linarith) (by linarith) b C
  | single q' =>
    have G : FreeRead (Z q.i) := hp ▸ freeSingle hh q'
    have hcode : number (Z q.i).code ≠ 0 := by rw [hp]; exact code_single_ne q'
    exact ⟨meanC_free_single' reg hh Z w q hpc q' hp top hm hα b C,
      meanB_free_all' reg hh Z w q hpc G hcode top hm hβ b C⟩
  | double P =>
    have G : FreeRead (Z q.i) := hp ▸ freeDouble hh P
    have h300 : 300 ≤ number (Z q.i).code := by rw [hp]; exact code_double P
    have hcode : number (Z q.i).code ≠ 0 := by omega
    exact ⟨meanC_free_double_all reg hh Z w q hpc P hp top hm (by linarith) b C,
      meanB_free_all' reg hh Z w q hpc G hcode top hm hβ b C⟩

end Reservations.Selection.System
