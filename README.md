# An Improved Approximation Ratio for Metric TSP via Double-Edge Deletion

**Swati Gupta** · **Mehrdad Sohrabi** · **Levent Tunçel**

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Theorem statement](Challenge.lean) · [Proof guide](RecursiveTSP/README.md) · [Verification](#checking-the-result)

[Karlin, Klein and Oveis Gharan](https://arxiv.org/abs/2007.01409) (KKO) gave the first randomized algorithm for general metric TSP with approximation ratio $3/2-\varepsilon$ for some $\varepsilon>10^{-36}$. [Gurvits, Klein and Leake](https://doi.org/10.4230/LIPIcs.ICALP.2024.79) refined its analysis to obtain $\varepsilon>10^{-34}$. [Zhao Song](https://www.preprints.org/manuscript/202609.0140/v1) further sharpened the analysis of the KKO algorithm, obtaining $\varepsilon>2.05522\times 10^{-30}$.

We obtain an approximation ratio of $3/2-10^{-7}$ with a different algorithm. Our two deletion procedures set aside selected edges before parity correction and incorporate the cost of restoring connectivity into the choice of the join. We retain the KKO tour as a candidate and analyze it in the nearly integral case.

For every feasible solution $x$ of the subtour elimination LP on a metric with at least three vertices, there is a Hamiltonian cycle $H$ satisfying

$$
c(H)\leq \left(\frac{3}{2}-10^{-7}\right)c^\top x
=1.4999999\,c^\top x.
$$

The [paper](paper/main.pdf) gives a randomized polynomial-time algorithm with this guarantee in expectation for rational inputs. **Lean 4 verifies the existence of a tour for every feasible LP point and the resulting bound on the integrality ratio.** The implementation, sampling precision, expected output cost of the specified algorithm and running time are outside the formal statement.

## Overview

In our [work on graphic TSP](https://arxiv.org/abs/2611.13585), we started with the entire graph $G$, added a join for its odd-degree vertices, and deleted both copies of selected doubled edges, restoring connectivity when necessary. In `StarDeletionLP`, we required that at least one edge of each removable star survive the deletions. We introduced `StarReconnectionLP` to relax this restriction and optimize parity correction and deletions jointly while accounting for the cost of restoring connectivity.

In September 2026, we began exploring the same idea for metric TSP. Here our starting point was a sampled spanning tree $T$. After adding a join $J$ for the odd-degree vertices of $T$, we wanted to delete both copies of selected edges in $T\cap J$. Unfortunately, we could not apply our graphic TSP argument directly. Our construction of removable stars relied on a depth-first search (DFS) tree. In the underlying unweighted graph, every spanning tree costs $n-1$. In the metric setting, however, we could not guarantee a DFS tree of cost at most the value of the subtour LP.

### Recursive removal and removable stars

When we revisited the problem in November, we wanted to explore removable systems that did not rely on DFS trees. Recursive removal gave us a way to construct such systems. For our analysis of a weighted version of `StarReconnectionLP`, the key was to group edges so that we could delete several doubled edges simultaneously without disconnecting the graph.

Suppose that removing a vertex $v$ from a connected graph leaves two components, $A$ and $B$. To restore connectivity, we may choose any one edge from $v$ to $A$ and any one edge from $v$ to $B$.

This is the basis of **recursive removal**. For each component $D$ left after removing $v$, group the edges from $v$ to $D$ into a star and recurse inside $D$. This gives a valid system of removable stars. Keeping at least one edge from each star preserves connectivity because each component reconnects to $v$ when we restore the vertices in reverse order.

We first used a spanning tree to guide the removal order, trying successive leaf removal and its reverse. The full graph supplied the available connections. Even on graphic instances, we could not prove a uniform improvement over $3/2$ with these rules. We had focused on the removal order for a given tree. The distribution from which we sampled the tree would prove crucial.

### Shortest-path metrics with bounded edge lengths

We began with cubic graphs whose edge lengths lie in $[1,\beta]$. We considered the shortest-path metric of such a graph, so distances in the metric completion could exceed $\beta$.

Doubling a spanning tree of the original graph costs at most $2\beta(n-1)$, while deleting both copies of any doubled edge saves at least two. For fixed $\beta$, a linear number of safe deletions in expectation would therefore save a constant fraction of the subtour LP value.

Suppose $J$ contains a tree edge $e$ incident to $v$ and a nontree edge $vw$. If the path in $T$ from $v$ to $w$ starts with $e$, then $vw$ reconnects the two sides when we delete both copies of $e$. We wanted a removable star that grouped $e$ with $vw$, so that the same argument would work for many edges at once.

We constructed three systems of removable stars from the sampled tree. Our aim was to analyze the weighted `StarReconnectionLP` for the best of the three.

A useful way to analyze `StarReconnectionLP` is to first remove all removable stars from the graph, find a join for the odd-degree vertices of the remaining graph, and double the cheapest edge of each star missed by the join. (On the sampled tree, removing a star is identical to reserving its unique tree edge, as we do in this manuscript.)

When the subtour LP solution is sufficiently far from integral, can we beat $3/2$ in expectation by a constant depending only on $\beta$?

1. **Left-to-right depth-first preorder.** Group the parent edge of each nonroot vertex with its nontree edges to earlier vertices.
2. **Right-to-left depth-first preorder.** Reverse the order of the children at every vertex and form the same groups.
3. **Bottom-up order.** Process the tree from the leaves toward the root. For each child, group the edge to its parent with all other edges from that parent into the child’s subtree.

Every replacement described above occurs in at least one system. If the path from $v$ to $w$ starts toward a child, the third system covers it. Otherwise $w$ is an ancestor of $v$ or lies in another branch, so at least one preorder visits $w$ before $v$. Within each system the replacements can be made simultaneously.

### The role of maximum entropy

Edge marginals alone were insufficient. On the unit complete graph with an even number of vertices, a star with a uniformly random center has the same edge marginals as a uniform spanning tree. Yet every vertex of the star has odd degree. A minimum perfect matching doubles one spoke, and deleting both copies would isolate its leaf.

The [maximum-entropy sampling method of Karlin, Klein and Oveis Gharan](https://arxiv.org/abs/2007.01409) gave us control over the distribution of vertex degrees. At a vertex of expected tree degree two, the probability of degree exactly two is at least $1/e$. At such a vertex, the join has even degree. Thus, if the join doubles a tree edge $e$ incident to this vertex, it must also contain another incident edge. If that edge crosses the cut defined by $e$, we can remove both copies of $e$ without disconnecting the graph.

Karlin et al. bound the expected cost of a minimum join. In the bounded-weight case, we wanted to account for the savings from deletions as well. Let $x$ denote our chosen optimal solution of the subtour LP on the metric completion. We first sampled a spanning tree $T$ using the maximum-entropy method with edge marginals derived from $x$. With $T$ fixed, we chose one of the three removable systems and decomposed $x/2$ into a convex combination of incidence vectors of joins for the odd-degree vertices of $T$.

Following the idea behind `StarDeletionLP`, we looked for doubled edges to delete after finding the join. Whenever a join $J$ in this decomposition contained both the tree edge $e$ of a star and a nontree edge of the same star, we deleted both copies of $e$ from $T+J$, saving $2c_e$. Each star retained at least one edge, so we could make all these deletions simultaneously without disconnecting the graph. Deleting two copies also preserved parity.

To analyze the weighted `StarReconnectionLP`, we started with the spanning subgraph $F$ consisting of all edges outside the chosen removable stars. We then chose a join in the original graph for the odd-degree vertices of $F$, added it to $F$, and restored connectivity by doubling the cheapest edge of each star missed by the join.

The analysis led to a natural distinction. If two edges incident to a vertex each carry nearly one unit of LP mass, little remains for alternative connections. When enough mass lay on edges with LP values bounded away from zero and one, we used the sampled tree and the three star families to obtain simultaneous deletions. In the nearly integral case, the edges with LP values close to one guided a different choice of spanning tree, followed by ordinary parity correction. This is similar to [Algorithm 2 of Oveis Gharan, Saberi and Singh](https://www2.isye.gatech.edu/~msingh94/publications/tsp.pdf) for graphic TSP, which uses a modified Christofides algorithm when $x$ is nearly integral and maximum-entropy rounding otherwise.

We eventually removed the restriction to 3-regular graphs and obtained a bound of $3/2-f(\beta)$, with $f(\beta)>0$ for every fixed $\beta$, around the end of November 2026.

### Arbitrary metrics

With arbitrary costs, a linear number of deletions can account for a negligible fraction of the LP value. To extend the argument, we studied the hierarchy of components formed by Kruskal’s algorithm. This allowed us to apply the removal argument to pieces joined by edges of comparable cost.

Our first proof gave a positive saving $\varepsilon$ smaller than $10^{-210}$. ChatGPT 6.3 subsequently refined the estimates and developed the form of recursive removal used in the present proof.

Our current algorithm for arbitrary metrics does not use `StarReconnectionLP`. The distinction between the fractional and nearly integral cases reappears, with near-integrality now arising at the level of bundles of edges between neighboring pieces.

The Lean proof establishes $\varepsilon=10^{-7}$, giving an upper bound of $1.4999999$ on the integrality ratio of the subtour LP.

### Contributions

The authors developed the bounded-weight strategy, which gives a uniform improvement over $3/2$ for each fixed $\beta$ when the underlying graph has edge lengths in $[1,\beta]$. They devised three recursive removal orders on the sampled tree (two depth-first preorders with opposite sibling orders and one bottom-up order) and proposed combining them with the maximum-entropy sampling method of [Karlin, Klein and Oveis Gharan (KKO)](https://arxiv.org/abs/2007.01409). The authors also introduced the idea of reserving tree edges before finding the join.

OpenAI’s ChatGPT (GPT-6 Astra, GPT-6.2 and GPT-6.3) contributed substantially to developing the two reservation procedures, analyzing the nearly integral case and refining the quantitative estimates. ChatGPT and Codex agents wrote the new Lean development and assisted with verification and exposition.

We thank **Troy Lee** for the [TSPGap formalization](https://doi.org/10.5281/zenodo.23341600), which includes [his Lean proof of Song’s integrality-gap bound](https://github.com/mahdi-jfri/tcs-formalizations/blob/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap/SongEndToEnd.lean), and **Mahdi JafariRaviz** for [the Lean 4.36 port used in this project](https://github.com/mahdi-jfri/tcs-formalizations/tree/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap). We use their work on the subtour LP, spanning trees, odd joins and maximum-entropy sampling. Our [vertex-splitting proof](RecursiveTSP/Twins.lean) adapts [Lee’s reduction](https://github.com/mahdi-jfri/tcs-formalizations/blob/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap/Split.lean) to preserve equal incidences.

## The formal result

Start with [Challenge.lean](Challenge.lean). The statement uses symmetric real matrices, sums over cuts, and a permutation of the vertices. It imports only Mathlib. The two matrices list each unordered pair twice, so the objective is divided by two. The route starts at $v$ and the permutation ends at $v$, accounting for the return edge.

[Solution.lean](Solution.lean) derives exactly that permutation statement from the tour theorem. [RecursiveTSP/Main.lean](RecursiveTSP/Main.lean) contains the principal results.

| Lean declaration in `RecursiveTSP` | Conclusion |
| --- | --- |
| `metric_tsp_tour_bound` | A Hamiltonian cycle exists for every feasible subtour point. |
| `metric_tsp_opt_bound` | The optimum tour costs at most $1.4999999$ times the LP optimum, including when the LP optimum is zero. |
| `subtour_integrality_ratio` | The supremum of the ratios over all finite instances with positive LP optimum is at most $1.4999999$. |

The [proof guide](RecursiveTSP/README.md) explains the definitions and the main arguments. The [paper-to-Lean map](verification/Proof_map.md) records differences between the two proofs, including the split root, the cost of repairs and the algorithmic analysis in Section 8.

## Building

Install [Git](https://git-scm.com/) and [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 in [lean-toolchain](lean-toolchain) and pins its dependencies in [lake-manifest.json](lake-manifest.json). From the root of a fresh checkout, run the following commands.

```bash
lake exe cache get
lake build
```

## Checking the result

To print the theorem statements, audit the axioms and replay the proofs in Lean’s kernel, run

```bash
bash check.sh
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [verification guide](verification/README.md) explains each check and its scope. To include the independent arithmetic check, dependency inspection and replay of all safe project declarations, run `bash scripts/audit.sh` with Python 3.11 or newer.

### Comparing the statement with the proof

Read [Challenge.lean](Challenge.lean) and [comparator.json](comparator.json) first. The specification contains one intentional `sorry`, as required by the [Lake Comparator format](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/). It is excluded from the default build. The proof imports no challenge module and contains no proof placeholders.

For a sandboxed comparison use a **fresh checkout** on Linux with `bubblewrap` available to a non-root user. Run the command before downloading caches or building in that checkout.

```bash
lake comparator --config comparator.json
```

Add `--paranoid` to request the additional kernel checkers distributed with Lean. See `lake help comparator` for the trust assumptions. The comparison covers `PaperAudit.permutation_tour_bound`. The integrality-ratio theorem is separately checked by the kernel replay.

The [GitHub Actions workflow](.github/workflows/verify.yml) runs the checks and a quick comparator pass on a hosted runner. That pass uses the existing build without Comparator’s inner sandbox. For independent verification, use the fresh-checkout procedure above.

## Repository guide

| Location | Contents |
| --- | --- |
| [paper/](paper/) | [Paper](paper/main.pdf), [LaTeX](paper/main.tex) and [bibliography](paper/references.bib) |
| [RecursiveTSP/](RecursiveTSP/) | Lean modules and proof guide |
| [verification/](verification/) | Proof replay, numerical checks and the paper-to-Lean map |
| [formalization.yaml](formalization.yaml) | Formalization metadata |

With a full TeX Live installation, run `bash scripts/build-paper.sh` to produce `build-pdf/main.pdf` without overwriting the distributed PDF.

## Dependencies and license

[Lake](lakefile.toml) pins [TSPGap](https://github.com/mahdi-jfri/tcs-formalizations/tree/de5f8b803154097eba0df93ef1b5318edfb684fb/TSPGap) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). See the [upstream TSPGap guide](https://github.com/mahdi-jfri/tcs-formalizations/blob/de5f8b803154097eba0df93ef1b5318edfb684fb/docs/tsp/README.md) for citation details. The separate [MetricTSPBelow3Over2](https://github.com/mahdi-jfri/MetricTSPBelow3Over2) repository was also consulted.

The Lean code carries the [Apache License 2.0](LICENSE). The paper and its LaTeX source are outside the scope of that license.

## Forthcoming work

We plan to publish a fully AI-generated exposition of a stronger bound on [Hexagon Math](https://hexagonmath.org/) soon. The proposed improvement is $\varepsilon = 0.000100437308$, giving an approximation ratio of $1.499899562692$.
