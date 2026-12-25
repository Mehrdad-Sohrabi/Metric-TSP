# Guide to the Lean proof

[Overview](../../../README.md) · [Challenge](../Challenge.lean) · [Matrix and permutation proof](../Solution.lean) · [Detailed proof map](../verification/Proof_map.md)

The statement `RecursiveTSP.subtour_integrality_ratio` in [Main.lean](Main.lean) gives a uniform bound over all finite metric instances with at least three vertices.

```lean
theorem subtour_integrality_ratio :
    integralityRatio Set.univ ≤ 3/2 - 1 / 10^7
```

## Statements to inspect

| File under RecursiveTSP | What to look for |
| --- | --- |
| Main.lean | `metric_tsp_tour_bound`, `metric_tsp_opt_bound`, `metric_tsp_ratio_bound`, `subtour_integrality_ratio` |
| Standard.lean | `explicit_subtour_bound` expands the statement down to Mathlib sets, sums, unordered pairs and Hamiltonian cycles. `bounded_subtour_ratio` uses the compact LP formulation. |
| Ratio.lean | Definitions of both objective sets, their infima, the set of quotients and its supremum. |
| Attainment.lean | `lpOpt_eq_bounded`, `lpOpt_attained` and `tourOpt_attained` verify the relation to the box-constrained LP and attainment of both minima. |
| Nonempty.lean | The unit discrete metric realizes ratio one at every size at least three. The set of ratios is bounded above. |

The vertex set is `Fin n` for each n ≥ 3. Costs are real, symmetric, nonnegative and satisfy the triangle inequality. Distinct vertices may have distance zero. Unordered pairs use `Sym2 (Fin n)`. The objective and every cut omit loops. The subtour constraints impose nonnegativity, degree two and capacity at least two on each nonempty proper cut. The two-vertex cut implies the upper bound one on each off-diagonal coordinate. Setting the diagonal to zero preserves every objective. The LP denominator in the supremum is restricted to positive values. The multiplicative inequality also holds at LP optimum zero.

A tour is a Mathlib Hamiltonian cycle in the complete simple graph. The cost is the sum over its edge list. The formalized conclusion is existence and the integrality ratio. Analysis of approximate sampling, implementation of a randomized algorithm and polynomial running time are outside this statement.

## Proof map

1. `Twins` splits a vertex and reduces to a distinguished edge of cost zero and LP value one. `Reduction` handles the easy alternatives, including the finite-size estimate, before assembling the three constructions in `Assembly`.
2. In `ResidualTheorem.lean`, `RecursiveTSP.local_decomposition` supplies the price hierarchy and the two deletion alternatives. The proof uses the recursive schedule, its forest, and the decomposition of the remaining pieces. If neither deletion gives the bound, the marked bundles have total floor value at least 0.936 times the LP cost.
3. `BoundaryTheorem` proves `boundary_representation`. The determinantal representation and the exterior-pair construction yield the acceptance probabilities for the marked bundles.
4. `PeakControl` and `TerminalTheorem` handle terminal shores, including the joint maximum for two competing payments. `Nonterminal` establishes the other cases with an independent reference tree. `PartnerRouting.combine` assembles the two assignments in `RecursiveTSP.clean_shore_routing` in Main.lean.
5. `RecursiveTSP.rounding_of_local` in EndToEnd.lean combines the hypotheses discharged by those modules. In `Main.lean`, taking infima gives the multiplicative inequality. Division for positive denominators and a supremum give the integrality ratio.

## Correspondence with the paper

The [paper](../../../paper/main.pdf) presents the randomized algorithm and its analysis. The Lean argument keeps the split vertices through the rounding step and projects back to the original instance. It bounds repair costs by doubling triggered reservations. The paper can use a cheaper connecting tree. The formal proof uses a forest-rank argument to bound the recursive tree cost. The [comparison table](../verification/Proof_map.md) identifies the relevant declarations.

The supplementary proof in [Solution.lean](../Solution.lean) expands the LP and tour definitions. It derives `PaperAudit.matrix_tour_bound` and then `PaperAudit.permutation_tour_bound`. The latter matches the external specification, without importing it.
