# Correspondence between the two proofs

The line numbers refer to [paper/main.tex](../../../paper/main.tex). The Lean names below are module names under RecursiveTSP followed by a starting line or a short range. These are suggested entry points into an argument, which can span multiple files. Run `lake env lean --run verification/ProofPath.lean` after building to inspect the dependencies of the tour theorem.

| Paper | Lean starting points | What to compare |
| --- | --- | --- |
| Theorem 1.1, lines 168–179 | Main 29–59, Standard 15–57 | The pointwise theorem, both optima and the supremum. The expected output of the stated algorithm requires Section 8 of the paper. |
| LP and tour definitions, lines 373–380 | TSPGap.Basic 28–63 in the pinned dependency, Attainment 19–135, Ratio 18–34, Nonempty 13–64 | The off-diagonal objective, degree and proper cuts agree. Normalizing the diagonal and including explicit upper bounds preserves LP cost. |
| Overall reduction | Reduction 98–159, EndToEnd 34, Assembly 72, Main 17–32 | The tour theorem discharges the reduction. Inspect the applications of local_decomposition, boundary_representation and clean_shore_routing. Hard is local to a branch. |
| Lemma 3.1, lines 382–490 | Pricing 195–248 and 338 | Formal repair adds two copies of each triggered reservation. A cheaper doubled repair tree in the paper fits the same budget. |
| Sampling, lines 491–654 | Twins 30–47 and 116–159, Reduction 143–159, WeightedTrees, BoundaryTheorem 12–33 | The root is split in both arguments. Lean keeps the twin instance through rounding and then projects back. |
| Section 4.1, lines 863–1069 | Threshold 42–98, Grid 45–110 and 150–194, GridCharges 89–141 | The ordinary shift yields a slightly larger defect bound in Lean. |
| Lemma 4.1, lines 1070–1441 | Proposals 138–169, Activation 57, 106 and 140, ExteriorPlan 304–351, RegionScore 110–185 | The activation and coloring arguments give total credit. Lean extracts favorable choices and uses a rational lower bound for one success. |
| Lemma 5.1, lines 1442–1628 | Removals 37–172, Pairs 50–92 and 156–287, ScheduleTree 88–158 | The schedule supplies two alternative links. Retaining one fixes parity. Ranked repair proves simultaneous connectivity. |
| Tree cost, lines 1629–1712 | Forest 172–226, OrderedLowForest 247 onward, Layers 185–224 | The paper uses induction on components. Lean uses the rank of a forest of cheap links and sums cost layers. |
| Proposition 6.1 and Appendix A.1–A.3 | GridBridges 203–226, Exposure 199–254, GridExposure 151–285 | The failed tests pay for the discarded pieces, bridges and exposed vertices. |
| Appendix A.4–A.5 | HallAssignments 98, BlockChoices 85, TwoPayment 215, LeafPayments 121–202, TerminalCount 99 | A second distinct edge is assigned only in the required case. Check the role of adjacent terminals. |
| Appendix A.6–A.7 | CandidateCharges 79–95, Discard 26–214, GridHierarchy 65–139, Budget 470–558, ResidualTheorem 19–29 | The selected sibling bundles survive the contraction. The final floor is at least 0.936 times the LP objective. |
| Lemma 7.1 and Appendix B.1–B.3 | Splits 17–83, Classification, Acceptance, Bundles 19–78, RoutingReduction 17–33 | Lean proves the application for the selected hierarchy. A separate standalone theorem for every abstract certificate is a stronger claim. |
| Appendix B.4, equation (25) | Clean 126–152, Deferred 43–101, PartnerSlots 26–50, Nonterminal 86–100 | The crossing test in Lean uses tree disconnection. PartnerSlots formalizes why the reversed pair cannot repeat the same test on the same edge. |
| Appendix B.5, equation (28) | CleanChance 13–42, TerminalPair 14–24, PeakBundle 15–17, PeakOne 92–156, PeakTwo 52–88, PeakControl 14–26 | Lean controls the expected maximum of the conditional total payments. Averaging before taking the maximum only lowers the required bound by convexity. |
| Appendix B.5.3–B.6 | SideCoin 29–85, CleanCoin 16–79, CleanParity 18–105, CleanTail 61–134, Charges 20–171, Bundles 171 | The current formula for the correction agrees. Both use the saving at the required scale. |
| Lemma 7.2 and Appendix C | Exterior 133–162 and 196–212, ProjectionLaw, ExteriorProof, BoundaryTheorem 12–33 | The law and acceptance probabilities are proved. The implementations of the determinant and one-success bounds differ. |
| Section 8, lines 1908–2036 | No corresponding algorithmic theorem | The sampling precision, expectation of the procedure and running time require the paper's arguments. The existential Lean theorem is already over the reals. |

The extra theorem [PaperAudit.permutation_tour_bound](../Solution.lean) is an alternative statement derived from Main. It lets a reader verify the conclusion using symmetric real matrices, a permutation and a sum over adjacent entries. It uses no library-specific LP or tour predicate in its statement.
