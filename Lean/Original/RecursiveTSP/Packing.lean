import TSPGap.Basic

/-! Cut packings on the complete graph. -/
namespace RecursiveTSP
open TSPGap Finset

variable {n : ℕ}

/-- Dual feasibility for the minimum-cost odd join. Either orientation of a cut
is allowed. Their prices both count against each edge. -/
structure CutPacking (c : Sym2 (Fin n) → ℝ) (O : Finset (Fin n))
    (p : Finset (Fin n) → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ p S
  odd : ∀ S, p S ≠ 0 → Odd (S ∩ O).card
  capacity : ∀ e ∈ edgeFinset n,
    (∑ S : Finset (Fin n), if e ∈ cutEdges S then p S else 0) ≤ c e

end RecursiveTSP
