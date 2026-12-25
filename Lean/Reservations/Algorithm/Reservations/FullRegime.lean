import Reservations.MeanMid

/-!
# The full regime of a type-zero mark at a marked top has probability `1/4` (Draft 6740–6753)

At a type-zero owner `k` whose mark has a marked top `ht M` (owner `M` with slots
`value M b`, `value M (!b)`), the draft puts `G = [h_M]`, `Z = [h_k + value M b]` and takes the need
`g_k = 1` on the *full regime* `G = Z = 0`. The draft states that `G, Z` are independent fair bits
given `[h_k] = 0`. Here the underlying fact is proved from `Distinct` alone: the three rows `h_k`,
`h_k + value M b` and `h_M` are fresh (`full_regime_fresh`), so by `local_table` their bits are
uniform and the event `[h_k] = [h_M] = [h_k + value M b] = 0` has probability `1/8`, i.e. `1/4`
given `[h_k] = 0`. (The probability statement itself is not restated here.)

This is the fact used to settle the type-zero upper donor in the configuration of Draft 7629–7630
(the earlier `J_gap7606.md` analysis): there `E(S | J_C) ≥ P(full regime) = 1/4`, since the source is one on the
full regime and the other conditions of `J_C` have pivots above the upper mark's top.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- The rows of the full-regime test are fresh. -/
theorem full_regime_fresh (hh : D.Distinct) {k M : J} (b : Bool)
    (top : D.Top (D.ht M) (D.mark k)) :
    D.Fresh ![D.mark k, D.mark k + D.value M b, D.mark M] := by
  have t1 : D.test (D.ht M) (D.value M b) = 1 := (D.top M b).2
  have t2 : D.test (D.ht M) (D.mark M) = 0 := D.mark_lower M _ le_rfl
  have h11 : (1:F) + 1 = 0 := by decide
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • ![D.mark k, D.mark k + D.value M b, D.mark M] i) = 0 at hu
    rw [Fin.sum_univ_three] at hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hu
    have e0 : u 0 = 0 := by
      have e := congrArg (D.test (D.ht M)) hu
      simp only [map_add, map_smul, top.2, t1, t2, h11, smul_eq_mul, mul_one, mul_zero, add_zero,
        map_zero] at e
      exact e
    rw [e0, zero_smul, zero_add] at hu
    have hv : D.value M b + D.mark M = D.value M (!b) := by
      rw [← D.partner M b, ← add_assoc, double_zero, zero_add]
    have e12 : u 1 = 0 ∧ u 2 = 0 := by
      rcases binary (u 1) with h1 | h1 <;> rcases binary (u 2) with h2 | h2
      · exact ⟨h1, h2⟩
      · rw [h1, h2, zero_smul, one_smul, zero_add] at hu
        exact absurd hu (hh.nz M)
      · rw [h1, h2, zero_smul, one_smul, add_zero] at hu
        have : D.mark k = D.value M b := by
          have := congrArg (· + D.value M b) hu
          simpa [add_assoc, double_zero] using this
        exact absurd this (hh.sep k M b)
      · rw [h1, h2, one_smul, one_smul, add_assoc, hv] at hu
        have : D.mark k = D.value M (!b) := by
          have := congrArg (· + D.value M (!b)) hu
          simpa [add_assoc, double_zero] using this
        exact absurd this (hh.sep k M (!b))
    funext i
    fin_cases i
    · exact e0
    · exact e12.1
    · exact e12.2
  · have nM := D.bound M
    intro i
    fin_cases i
    · exact below_of_top_lt top nM
    · intro l hl
      show D.test l (D.mark k + D.value M b) = 0
      rw [map_add, top.1 l (by omega), (D.top M b).1 l (by omega), add_zero]
    · intro l hl
      exact D.mark_lower M l (by omega)

end Reservations.Selection.System
