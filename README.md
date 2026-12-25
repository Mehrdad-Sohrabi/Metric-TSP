# A Deterministic 1.499899562692-Approximation Algorithm for Metric TSP

**Swati Gupta** · **Mehrdad Sohrabi** · **Levent Tunçel**

[Working draft (1.4999999)](paper/main.pdf) · [Draft LaTeX source](paper/main.tex) · [Original Lean proof (1.4999999)](Lean/Original/) · [Reservations Lean proofs (1.499899562692)](Lean/Reservations/) · [What each proves](#the-formal-result) · [Verification](#checking-the-result)

[Karlin, Klein and Oveis Gharan](https://arxiv.org/abs/2007.01409) (KKO) gave the first randomized algorithm for general metric TSP with approximation ratio $3/2-\varepsilon$ for some $\varepsilon>10^{-36}$. [Gurvits, Klein and Leake](https://doi.org/10.4230/LIPIcs.ICALP.2024.79) refined their analysis to obtain $\varepsilon>10^{-34}$. [Zhao Song](https://www.preprints.org/manuscript/202609.0140/v1) further sharpened the analysis of the KKO algorithm, obtaining $\varepsilon>2.05522\times 10^{-30}$.

We give a [deterministic polynomial-time algorithm](Lean/Reservations/Algorithm/CloudPolynomialFinal.lean#L11-L28) for metric TSP with rational costs and approximation ratio **1.499899562692**.

For every real metric $c$ on at least three vertices and every feasible solution $x$ of the subtour elimination LP, there is a Hamiltonian cycle $H$ satisfying

$$
c(H) \leq \left(\frac{3}{2}-0.000100437308\right)c^\top x
= 1.499899562692\,c^\top x.
$$

The [tour bound](Lean/Reservations/Ratio/ExplicitClaim.lean#L10-L30) is strict whenever $c^\top x>0$. The [integrality ratio of the subtour LP](Lean/Reservations/Ratio/ExplicitClaim.lean#L32-L35) is strictly below $1.499899562692$. For rational costs, the algorithm takes the cost matrix alone and returns a single tour satisfying the bound for every feasible $x$.

The [working draft](paper/main.pdf) describes our earlier randomized polynomial-time algorithm, which achieves an approximation ratio of $3/2-10^{-7}=1.4999999$ in expectation for rational inputs.

## Overview of the $3/2-10^{-7}$ algorithm

In our [work on graphic TSP](https://arxiv.org/abs/2611.13585), we started with the entire graph $G$, added a join for its odd-degree vertices, and deleted both copies of selected doubled edges, restoring connectivity when necessary. In `StarDeletionLP`, we required that at least one edge of each removable star survive the deletions. We introduced `StarReconnectionLP` to relax this restriction and optimize parity correction and deletions jointly while accounting for the cost of restoring connectivity.

In September 2026, we began exploring the same idea for metric TSP. Here our starting point was a sampled spanning tree $T$. After adding a join $J$ for the odd-degree vertices of $T$, we wanted to delete both copies of selected edges in $T\cap J$. Unfortunately, we could not apply our graphic TSP argument directly. Our construction of removable stars relied on a depth-first search (DFS) tree. In the underlying unweighted graph, every spanning tree costs $n-1$. In the metric setting, however, we could not guarantee a DFS tree of cost at most the value of the subtour LP.

### Recursive removal and removable stars

When we revisited the problem in November, we wanted to explore removable systems that did not rely on DFS trees. Recursive removal gave us a way to construct such systems. For our analysis of a weighted version of `StarReconnectionLP`, the key was to group edges so that we could delete several doubled edges simultaneously without disconnecting the graph.

Suppose that removing a vertex $v$ from a connected graph leaves two components, $A$ and $B$. To restore connectivity, we may choose any one edge from $v$ to $A$ and any one edge from $v$ to $B$.

This is the basis of **recursive removal**. For each component $D$ left after removing $v$, group the edges from $v$ to $D$ into a star and recurse inside $D$. This gives a valid system of removable stars. Keeping at least one edge from each star preserves connectivity because each component reconnects to $v$ when we restore the vertices in reverse order.

We first used a spanning tree to guide the removal order, trying successive leaf removal and its reverse. The full graph supplied the available connections. Even on graphic instances, we could not prove a uniform improvement over $3/2$ with these rules. We had focused on the removal order for a given tree. The distribution from which we sampled the tree would prove crucial.

### Shortest-path metrics with bounded edge lengths

We began with cubic graphs whose edge lengths lie in $[1,\beta]$. We considered the shortest-path metric of such a graph, so distances in the metric completion could exceed $\beta$.

Our goal was to sample a spanning tree, correct parity, and delete as many doubled edges as possible while preserving connectivity. For fixed $\beta$, a linear number of such deletions in expectation would suffice to obtain a uniform improvement over $3/2$.

Suppose $J$ contains a tree edge $e$ incident to $v$ and a nontree edge $vw$. If the path in $T$ from $v$ to $w$ starts with $e$, then $vw$ reconnects the two sides when we delete both copies of $e$. We wanted a removable star that grouped $e$ with $vw$, so that the same argument would work for many edges at once.

We constructed three systems of removable stars from the sampled tree. Our aim was to analyze the weighted `StarReconnectionLP` for the best of the three.

When the subtour LP solution is sufficiently far from integral, can we beat $3/2$ in expectation by a constant depending only on $\beta$?

1. **Left-to-right depth-first preorder.** Group the parent edge of each nonroot vertex with its nontree edges to earlier vertices.
2. **Right-to-left depth-first preorder.** Reverse the order of the children at every vertex and form the same groups.
3. **Bottom-up order.** Process the tree from the leaves toward the root. For each child, group the edge to its parent with all other edges from that parent into the child’s subtree.

Every replacement described above occurs in at least one system. If the path from $v$ to $w$ starts toward a child, the third system covers it. Otherwise $w$ is an ancestor of $v$ or lies in another branch, so at least one preorder visits $w$ before $v$. Within each system the replacements can be made simultaneously.

### The role of maximum entropy

Edge marginals alone were insufficient. On the unit complete graph with an even number of vertices, a star with a uniformly random center has the same edge marginals as a uniform spanning tree. Yet every vertex of the star has odd degree. A minimum perfect matching doubles one spoke, and deleting both copies would isolate its leaf.

The [maximum-entropy sampling method of Karlin, Klein and Oveis Gharan](https://arxiv.org/abs/2007.01409) gave us control over the distribution of vertex degrees. At a vertex of expected tree degree two, the probability of degree exactly two is at least $1/e$. At such a vertex, the join has even degree. Thus, if the join doubles a tree edge $e$ incident to this vertex, it must also contain another incident edge. If that edge crosses the cut defined by $e$, we can remove both copies of $e$ without disconnecting the graph.

This observation sparked our interest in exploring just how much `StarDeletionLP` and `StarReconnectionLP` could achieve on trees sampled from the maximum-entropy distribution.

Karlin et al. bound the expected cost of a minimum join. In the bounded-weight case, we wanted to account for the savings from deletions as well. Let $x$ denote our chosen optimal solution of the subtour LP on the metric completion. We first sampled a spanning tree $T$ using the maximum-entropy method with edge marginals derived from $x$. With $T$ fixed, we chose one of the three removable systems and decomposed $x/2$ into a convex combination of incidence vectors of joins for the odd-degree vertices of $T$.

Following the idea behind `StarDeletionLP`, we looked for doubled edges to delete after finding the join. Whenever a join $J$ in this decomposition contained both the tree edge $e$ of a star and a nontree edge of the same star, we deleted both copies of $e$ from $T+J$, saving $2c_e$. Each star retained at least one edge, so we could make all these deletions simultaneously without disconnecting the graph. Deleting two copies also preserved parity.

### From StarReconnectionLP to reservation

In our work on graphic TSP, moving from `StarDeletionLP` to `StarReconnectionLP` played an important role in improving our approximation guarantee. We found ourselves in a similar situation here.

One way to obtain an upper bound on the optimal value of the weighted `StarReconnectionLP` is to remove all the removable stars, find a join in the original graph for the odd-degree vertices of the remaining graph, and double the cheapest edge of each star missed by the join.

In fact, the weighted `StarReconnectionLP` finds an optimal join for this objective. Intuitively, the first edge selected from each star receives a discount equal to twice the cost of its cheapest edge, while every subsequent edge is charged its original cost.

This led us to one of the key ideas of our work on metric TSP, which we call **reservation**. After sampling a spanning tree, we remove some of its edges and find a parity correction for the resulting forest. Our hope is that the parity correction itself will significantly reduce the number of connected components. We then contract each remaining component, find a minimum spanning tree of the contracted graph, and double its edges. (Another particularly useful feature of reservation is that it extends naturally to contracted graphs.)

The key is that we can already account for the cost of restoring connectivity when choosing the parity correction.

The analysis led to a natural distinction. If two edges incident to a vertex each carry nearly one unit of LP mass, little remains for alternative connections. When enough mass lay on edges with LP values bounded away from zero and one, we used the sampled tree and the three star families to obtain simultaneous deletions. In the nearly integral case, the edges with LP values close to one guided a different choice of spanning tree, followed by ordinary parity correction. This is similar to [Algorithm 2 of Oveis Gharan, Saberi and Singh](https://www2.isye.gatech.edu/~msingh94/publications/tsp.pdf) for graphic TSP, which uses a modified Christofides algorithm when $x$ is nearly integral and maximum-entropy rounding otherwise.

We eventually removed the restriction to 3-regular graphs and obtained a bound of $3/2-f(\beta)$, with $f(\beta)>0$ for every fixed $\beta$, around the end of November 2026.

### Arbitrary metrics

With arbitrary costs, a linear number of deletions can account for a negligible fraction of the LP value. To extend the argument, we studied the hierarchy of components formed by Kruskal’s algorithm. By grouping edges of comparable cost into intervals and contracting the components formed at lower prices, we could apply our removal argument at different price scales. (Much of the work on this extension was with the assistance of AI.)

Another fascinating property of maximum-entropy spanning trees proved crucial here. Conditioned on a set of vertices inducing a tree, the tree inside that set and the tree obtained by contracting it are independent. Together with Kruskal’s hierarchy, this allowed us to recover much of the intuition behind our bounded-weight argument at each price scale. We will not go into the details here.

Our first proof gave a positive saving $\varepsilon$ smaller than $10^{-210}$. Refining the estimates and the recursive removal procedure brought the saving to $10^{-7}$.

For arbitrary metrics, the earlier algorithm dispenses with `StarReconnectionLP`. Near-integrality now concerns a *bundle* of edges joining two neighboring pieces. The total LP mass of a bundle can be close to one even when each individual edge has very small LP value.

If the minimum spanning tree tour and both reservation procedures save too little, almost all the LP cost lies in such nearly integral bundles. We use these bundles to bound the expected cost of parity correction on the KKO tree. The [original Lean proof](Lean/Original/RecursiveTSP/Main.lean#L56-L59) establishes the resulting integrality-ratio bound of $1.4999999$.

### Contributions

The authors developed the underlying approach of combining the maximum-entropy spanning-tree sampling method of [Karlin, Klein and Oveis Gharan (KKO)](https://arxiv.org/abs/2007.01409) with the deletion of doubled edges, drawing on their earlier work on removable systems for graphic TSP. The authors also introduced recursive removal, which provides a systematic way to determine which doubled edges can be deleted together and which reconnections are needed to restore connectivity.

Another major contribution of the authors was the idea of reserving tree edges before parity correction, allowing the join itself to restore connectivity. This reservation principle underlies both approximation guarantees obtained in this work.

The authors developed the complete bounded-weight strategy. They showed that when the subtour LP solution is sufficiently far from integral, their construction yields a uniform improvement over $3/2$ for every fixed $\beta$.

With the assistance of OpenAI’s ChatGPT, particularly GPT-6, GPT-6.2 and GPT-6.3, the authors extended this strategy to arbitrary metrics using the hierarchy of components formed by Kruskal’s algorithm. ChatGPT contributed substantially to developing two reservation procedures based on the authors’ original principle, analyzing the nearly integral case and refining the quantitative estimates, ultimately obtaining an improvement of $10^{-7}$ over $3/2$.

Building on the same reservation framework, GPT-6.3 Astra improved the saving to $0.000100437308>10^{-4}$, yielding a deterministic polynomial-time approximation algorithm with ratio $1.499899562692$. The main development was a new treatment of the nearly integral case through directed covering and signed projection, together with sharper estimates for the reservation procedures. ChatGPT and Codex agents wrote the Lean formalizations and assisted with verification and exposition.

We thank **Troy Lee** for the [TSPGap formalization](https://doi.org/10.5281/zenodo.23341600), which includes [his Lean proof of Song’s integrality-gap bound](https://github.com/mahdi-jfri/tcs-formalizations/blob/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap/SongEndToEnd.lean), and **Mahdi JafariRaviz** for [the Lean 4.36 port used in this project](https://github.com/mahdi-jfri/tcs-formalizations/tree/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap). We use their work on the subtour LP, spanning trees, odd joins and maximum-entropy sampling. Our [vertex-splitting proof](Lean/Original/RecursiveTSP/Twins.lean) adapts [Lee’s reduction](https://github.com/mahdi-jfri/tcs-formalizations/blob/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap/Split.lean) to preserve equal incidences.

## The formal result

Both Lean 4.36.0 developments cover metric TSP on at least three vertices. Select a folder to browse its source, a theorem to read the precise statement, or a verification guide to run the checks locally.

| Lean project | What Lean proves | How to verify |
| --- | --- | --- |
| [Original](Lean/Original/) | For every feasible subtour LP point, a [tour](Lean/Original/RecursiveTSP/Main.lean#L28-L44) costs at most $1.4999999$ times its value. The [integrality ratio](Lean/Original/RecursiveTSP/Main.lean#L56-L59) is at most $1.4999999$. | [Original instructions](Lean/Original/README.md) |
| [Reservations](Lean/Reservations/) | For real metrics, the [integrality ratio](Lean/Reservations/Ratio/ExplicitClaim.lean#L32-L35) is strictly below $1.499899562692$. For rational metrics, a [deterministic polynomial-time solver](Lean/Reservations/Algorithm/CloudPolynomialFinal.lean#L11-L28) achieves a $1.499899562692$ approximation. | [Reservations instructions](Lean/Reservations/README.md) |

### Reservations development

The two Lake projects can be verified independently. [Ratio](Lean/Reservations/Ratio/) gives the [tour bound with all metric and LP assumptions written out](Lean/Reservations/Ratio/ExplicitClaim.lean#L10-L30) and the [proof of the uniform bound](Lean/Reservations/Ratio/Reservations/CloudRatioFinal.lean#L16-L31). [Algorithm](Lean/Reservations/Algorithm/) verifies two input formats. The solver takes the rational cost matrix alone and bounds the tour cost against every feasible real LP point. The [rounding algorithm](Lean/Reservations/Algorithm/CloudPolynomialFinal.lean#L30-L37) also takes a rational feasible LP point and guarantees the factor relative to that point.

### Original development

The original Lean proof establishes tour existence and the integrality-ratio bound. Section 8 of the [working draft](paper/main.pdf) gives the sampling, expected-cost and running-time arguments for the randomized algorithm. The [deterministic polynomial-time theorem](Lean/Reservations/Algorithm/CloudPolynomialFinal.lean#L11-L28) belongs to Reservations.

Start with [Challenge.lean](Lean/Original/Challenge.lean). The statement uses symmetric real matrices, sums over cuts, and a permutation of the vertices. It imports only Mathlib. The two matrices list each unordered pair twice, so the objective is divided by two. The route starts at $v$ and the permutation ends at $v$, accounting for the return edge.

[Solution.lean](Lean/Original/Solution.lean) derives exactly that permutation statement from the tour theorem. [RecursiveTSP/Main.lean](Lean/Original/RecursiveTSP/Main.lean) contains the principal results.

| Lean declaration in `RecursiveTSP` | Conclusion |
| --- | --- |
| `metric_tsp_tour_bound` | A Hamiltonian cycle exists for every feasible subtour point. |
| `metric_tsp_opt_bound` | The optimum tour costs at most $1.4999999$ times the LP optimum, including when the LP optimum is zero. |
| `subtour_integrality_ratio` | The supremum of the ratios over all finite instances with positive LP optimum is at most $1.4999999$. |

The [proof guide](Lean/Original/RecursiveTSP/README.md) explains the definitions and the main arguments. The [paper-to-Lean map](Lean/Original/verification/Proof_map.md) records differences between the two proofs, including the split root, the cost of repairs and the algorithmic analysis in Section 8.

## Building

Install [Git](https://git-scm.com/) and [elan](https://github.com/leanprover/elan). Each project has its own pinned toolchain and Lake manifest. Use Linux with Bash and GNU `sha256sum`. From the repository root, run the setup command for each project you want to verify. The first build needs network access.

```bash
(cd Lean/Original && lake exe cache get && lake build)
(cd Lean/Reservations/Ratio && lake exe cache get)
(cd Lean/Reservations/Algorithm && lake exe cache get)
```

## Checking the result

Each command builds the required targets, checks the final statements, audits axioms and replays proofs in Lean's kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Development | Command from the repository root |
| --- | --- |
| Original | `bash Lean/Original/check.sh` |
| Reservations, both projects | `bash Lean/Reservations/check.sh` |
| Reservations, ratio only | `bash Lean/Reservations/check.sh ratio` |
| Reservations, algorithm only | `bash Lean/Reservations/check.sh algorithm` |

For the original [extended verification](Lean/Original/verification/README.md), run `bash Lean/Original/scripts/audit.sh` with Python 3.11 or newer. The [Reservations checks](Lean/Reservations/README.md) can take several hours. Look for `Kernel replay succeeded.` once per Reservations project.

### Comparing the original statement with the proof

Read [Challenge.lean](Lean/Original/Challenge.lean) and [comparator.json](Lean/Original/comparator.json) first. The specification contains one intentional `sorry`, as required by the [Lake Comparator format](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/). It is excluded from the default build. The proof imports no challenge module and contains no proof placeholders.

For a sandboxed comparison use a **fresh checkout** on Linux with `bubblewrap` available to a non-root user. Run the command before downloading caches or building in that checkout.

```bash
(cd Lean/Original && lake comparator --config comparator.json)
```

Add `--paranoid` to request the additional kernel checkers distributed with Lean. See `lake help comparator` for the trust assumptions. The comparison covers `PaperAudit.permutation_tour_bound`. The integrality-ratio theorem is separately checked by the kernel replay.

### Running the checks on GitHub

Open **Actions → Verify metric TSP → Run workflow**, select `main` and choose a target. Select `ratio` or `algorithm` for one Reservations proof, `original` for the original proof, or `all` for all three. You can also run the workflow from the GitHub CLI.

```bash
gh workflow run verify.yml --ref main -f target=ratio
```

The [workflow](.github/workflows/verify.yml) checks source hashes, local links and numerical bounds on pushes to `main`, and on pull requests. Pushes to `main` and pull requests also run the original proof and the comparator. The comparator reuses the build without its inner sandbox. For an independent comparison, use the fresh-checkout procedure above.

The [Reservations jobs](.github/workflows/reservations.yml) run on request. Each project builds in two stages, then runs the same verification script as the local check. Look for `Kernel replay succeeded.` in the final job for each selected project. These jobs can consume several hours of Actions time and temporary storage. If a hosted runner runs out of space or time, set the repository variable `RESERVATIONS_RUNNER` to the label of a larger Linux runner or use the local commands above.

## Repository guide

| Location | Contents |
| --- | --- |
| [paper/](paper/) | [Paper](paper/main.pdf), [LaTeX](paper/main.tex) and [bibliography](paper/references.bib) |
| [RecursiveTSP/](Lean/Original/RecursiveTSP/) | Lean modules and proof guide |
| [verification/](Lean/Original/verification/) | Proof replay, numerical checks and the paper-to-Lean map |
| [formalization.yaml](formalization.yaml) | Metadata for the original formalization |

With a full TeX Live installation, run `bash scripts/build-paper.sh` to produce `build-pdf/main.pdf` without overwriting the distributed PDF.

## Dependencies and license

[Lake](Lean/Original/lakefile.toml) pins [TSPGap](https://github.com/mahdi-jfri/tcs-formalizations/tree/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). See the [upstream TSPGap guide](https://github.com/mahdi-jfri/tcs-formalizations/blob/de5f8b803154097eba0df93ef1b5318edfb684fb/docs/tsp/README.md) for citation details. The separate [MetricTSPBelow3Over2](https://github.com/mahdi-jfri/MetricTSPBelow3Over2) repository was also consulted.

The Lean code carries the [Apache License 2.0](LICENSE). The paper and its LaTeX source are outside the scope of that license.

## Forthcoming work

We plan to submit our paper on the $1.499899562692$ bound to [Hexagon Math](https://hexagonmath.org/) soon.
