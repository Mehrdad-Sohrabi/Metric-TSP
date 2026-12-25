import Reservations.SpanRestricted

/-!
# `MeanBounds` for a single lower donor whose mark is above the upper mark (`m < l`, `top(h_a) > m`)

Draft 7629–7630 with the correction of the earlier `J_gap7606.md` analysis. For a type-one owner whose lower
donor `q.i` is singly represented (`h_a = c1 + c2`, `c2 = value q'.k q'.c` with `ht q'.k = top(h_a)`)
and whose upper mark `h_i` has top `m < l` with `m < top(h_a)`:

* `h_i` outside the span of the lower pair rows: the lower donor is unrestricted
  (`meanBounds_mid_span`);
* `h_i = c1 + h_c2` or `h_c1 + h_c2`: the lower donor restricted by one equation still gives
  `1/4`, `7/32` (`meanBounds_span_restricted`);
* `h_i = c1 + h_c1 + h_c2` (normal `(1,1,1)`, lower donor only `1/8`): the upper donor must pay.
  `meanBounds_high_single` takes this case as a hypothesis; `meanBounds_high_single_full`
  discharges it when the upper donor has type zero with a marked top (`meanBounds_upper_full`,
  under the plan property `FullRegimeNeed`).

These are the bounds for every `α ≤ 64`, `β ≤ 56` (the same bonuses as `meanBounds_lower_free`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- **Both mean bounds at a single lower donor with `m < l` and `top(h_a) > m`**, given the
normal-`(1,1,1)` case. -/
theorem meanBounds_high_single (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {q' : D.SinglePair q.i} (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k))
    (hml : m < D.ht q.i) (hk : m < D.ht q'.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool)
    (h7 : D.mark q.k = D.value q'.i q'.b + D.mark q'.i + D.mark q'.k →
      (w.numbers j).takeC ≤
          D.stageMean j b C (!C)
            (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
        (w.numbers j).takeB ≤
          D.stageMean j b C false
            (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b))) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hspan : ∀ u : Fin 4 → F, combination (D.pairRows q'.i q'.k q'.b q'.c) u ≠ D.mark q.k
  · exact meanBounds_mid_span reg hh Z w q hpc hZ top hml hspan hα hβ b C
  · push Not at hspan
    obtain ⟨u, hu⟩ := hspan
    rcases span_cases_high hh q q' top hk u hu with h | h | h
    · exact meanBounds_span_restricted reg hh Z w q hpc hZ (Or.inl h) hα hβ b C
    · exact meanBounds_span_restricted reg hh Z w q hpc hZ (Or.inr h) hα hβ b C
    · exact h7 h

/-- **Both mean bounds at a single lower donor with `m < l` and `top(h_a) > m`, when the upper
donor has type zero with a marked top** (under `NeedsReadable` and the concrete-need property
`FullRegimeNeed`). -/
theorem meanBounds_high_single_full (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {q' : D.SinglePair q.i}
    (hZ : Z q.i = .single q') {M : J} (top : D.Top (D.ht M) (D.mark q.k))
    (h0 : number (Z q.k).code = 0) (hml : D.ht M < D.ht q.i) (hk : D.ht M < D.ht q'.k)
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
  exact meanBounds_high_single reg hh Z w q hpc hZ top hml hk hα hβ b C (fun _ =>
    meanBounds_upper_full reg hh Z w hw hfr q hpc top h0 hml ta hk hα (by linarith) b C)

end Reservations.Selection.System
