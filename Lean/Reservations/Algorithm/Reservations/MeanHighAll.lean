import Reservations.UnmarkedCover

/-!
# `MeanBounds` for a single lower donor above the upper mark, with a type-zero upper donor

Combines `meanBounds_high_single` (lower donor unrestricted, or restricted by one equation) with
the two type-zero covers of the normal-`(1,1,1)` case: the full regime at a marked top
(`meanBounds_upper_full`, `FullRegimeNeed`) and the exact fee mean at an unmarked top
(`meanBounds_upper_unmarked`, `UnmarkedNeed`). For a single lower donor with `m < l` and
`top(h_a) > m` and a type-zero upper donor, both `MeanBounds` fields hold for `α ≤ 64`, `β ≤ 56`.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- **Both mean bounds at a single lower donor with `m < l` and `top(h_a) > m` and a type-zero
upper donor**, whatever the upper mark's top. -/
theorem meanBounds_high_single_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {q' : D.SinglePair q.i}
    (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k))
    (h0 : number (Z q.k).code = 0) (hml : m < D.ht q.i) (hk : m < D.ht q'.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have ta : D.Top (D.ht q'.k) (D.mark q.i) := by
    have e := q'.pair
    rw [add_comm] at e
    exact D.repr_top q'.c q'.b q'.earlier e
  refine meanBounds_high_single reg hh Z w q hpc hZ top hml hk hα hβ b C (fun _ => ?_)
  by_cases hm : ∃ M : J, D.ht M = m
  · obtain ⟨M, hM⟩ := hm
    subst hM
    exact meanBounds_upper_full reg hh Z w hw hfr q hpc top h0 hml ta hk hα (by linarith) b C
  · push Not at hm
    exact meanBounds_upper_unmarked reg hh Z w hw hun q hpc top hm h0 hml ta hk
      (by linarith) (by linarith) b C

end Reservations.Selection.System
