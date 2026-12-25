import Reservations.MeanMidDouble

/-!
# A type-zero upper donor covers every lower donor when `m < l` and `top(h_a) > m`

`meanBounds_upper_full` (marked top) and `meanBounds_upper_unmarked` (unmarked top) use only the
upper donor: its source on its full regime, respectively its exact fee mean, together with the
independence of the other rows of `J_C`, `J_B`, which have private tops above `m`. So for a
type-zero upper donor with `m < l` and `top(h_a) > m`, both `MeanBounds` fields hold for `α ≤ 64`,
`β ≤ 64`, whatever the lower donor (single, double, or type zero) (`meanBounds_upper_zero`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- **Both mean bounds through a type-zero upper donor, for every lower donor**, when `m < l`
and `top(h_a) > m`. -/
theorem meanBounds_upper_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {m : ℕ} (top : D.Top m (D.mark q.k))
    (h0 : number (Z q.k).code = 0) (hml : m < D.ht q.i) {T : ℕ} (ta : D.Top T (D.mark q.i))
    (hT : m < T) (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hm : ∃ M : J, D.ht M = m
  · obtain ⟨M, hM⟩ := hm
    subst hM
    exact meanBounds_upper_full reg hh Z w hw hfr q hpc top h0 hml ta hT hα hβ b C
  · push Not at hm
    exact meanBounds_upper_unmarked reg hh Z w hw hun q hpc top hm h0 hml ta hT
      (by linarith) (by linarith) b C

end Reservations.Selection.System
