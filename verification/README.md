# Reproducing the verification

[Main result](../RecursiveTSP/Main.lean) · [Proof map](Proof_map.md) · [Permutation statement](../Challenge.lean)

Run the following from the repository root. Use the pinned toolchain, Git and Python 3.11 or newer.

```bash
lake exe cache get
bash scripts/audit.sh
```

The script runs the release checks, numerical estimates, Lean build, axiom inspection, proof replay and source inventory. The default is two Lean threads. Set `LEAN_NUM_THREADS=1` to reduce peak memory use. To check only the numerical estimates, run `python3 verification/check_constants.py`. They use rational arithmetic and Taylor bounds on exponentials. These checks assume the mathematical reductions that lead to the inequalities.

## Project audit

* `Check.lean` prints definitions, theorem types and axiom dependencies. `CheckStandard.lean` prints the alternative statements.
* `Audit.lean` examines the transitive axiom dependencies of declarations attributed to the `RecursiveTSP` modules, including private and generated declarations. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. The extended replay also checks the two public results in `Solution.lean`.
* `Replay.lean` replays the proof modules together in the Lean kernel starting from the external imports. Lean-generated unsafe implementation helpers are excluded from kernel replay. The axiom audit includes the generated declarations.
* `Fresh.lean` collects the dependencies of the five main results, including those from the libraries, checks the axiom names, and replays the proof terms in an empty Lean kernel environment. This uses Lean's own kernel.

The 167 project modules contain 4,800 distinct declaration names. The axiom audit counts 4,799 of them because Lean attributes `TSPGap.betweenEdges.eq_1` to the imported module `TSPGap.Polygon`. The project replay starts from all 4,800 names and excludes two compiler-generated helpers, `RecursiveTSP.RouteKind.ctorIdx._impl` and `RecursiveTSP.Retention.FarTest.ctorIdx._impl`, leaving 4,798 distinct names submitted for replay. Neither helper occurs in the proof of `metric_tsp_tour_bound`.

The fresh replay of the five main statements checks 69,960 declarations including all their transitive dependencies.

## Additional checks

- [ProofPath.lean](ProofPath.lean) inspects the proof dependencies of the pointwise theorem.
- [ExpandedReplay.lean](ExpandedReplay.lean) includes the two derived statements from [Solution.lean](../Solution.lean) in a fourteen-target replay.
- [Inventory.lean](Inventory.lean) compares module data with the declarations attributed to the project.
- [AllSafe.lean](AllSafe.lean) starts with the 4,797 safe names attributed to project modules and replays their transitive closure in an empty kernel environment.
