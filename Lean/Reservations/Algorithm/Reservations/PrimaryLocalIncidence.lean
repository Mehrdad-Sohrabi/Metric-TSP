import Reservations.PrimaryLocalShift
/-!
# Reduction of both donor allocations to incidence inequalities (§13)

The initial flow only needs cuts on zero owners. The second flow
only needs local words on adjacent ordinary type-one marks.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.TwoFlows
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} (Z : D.Family) (raw : J → ℕ)

structure Incidence (Z : D.Family) (raw : J → ℕ) : Prop where
  zero : ∃ T : ZeroData Z, T.Local ∧ T.Test
  single : Individual Z raw
  paths : FixedShares.Words Z (reserved Z raw)

theorem funded (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (facts : FixedShares.PathFacts Z) (h : Incidence Z raw) :
    FixedShares.Funded Z raw := by
  obtain ⟨T,loc,hall⟩ := h.zero
  exact (reset Z raw T).funded reg hh ex loc hall (price_test Z raw T h.single)
    (FixedShares.words_fit facts h.paths)

#print axioms funded
end Reservations.Selection.System.Transfer.TwoFlows
