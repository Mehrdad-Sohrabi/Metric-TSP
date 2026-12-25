module

public import Deterministic.Costs

/-!
## The remaining combinatorial obligation

A routine sees an integer distance table and an exact LP edge vector. Its
output is the connected even multigraph immediately before shortcutting.
Neither a tour nor an optimal LP solver is supplied as a hypothesis.
-/

@[expose] public section

namespace Reservations
open MetricTSP

abbrev Repair := List ℕ × List ℚ → Edges

/-- This is the open cost and connectivity obligation for the reservation
and signed projection constructions of the manuscript. -/
def RepairBound (A : Repair) : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (c : Fin n → Fin n → ℕ), IsMetric c →
    ∀ (xs : List ℚ), xs.length = (edgePairs n).length →
      IsHeldKarpFeasible (edgeVec n xs) →
      ∃ M : Multiset (Sym2 (Fin n)), Repaired (A (instanceList c, xs)) M ∧
        (M.map (symCost c)).sum ≤ margin * lpCost (symCost c) (edgeVec n xs)

/-- The deterministic output for an integer instance and supplied LP solution. -/
def finish (A : Repair) (p : List ℕ × List ℚ) : List ℕ :=
  eulerShortcut (p.1.headD 0) (A p)

/-- The deterministic output for a rational instance and supplied LP solution. -/
def supplied (A : Repair) (p : MatrixInput × List ℚ) : List ℕ :=
  finish A (normalize p.1, p.2)

theorem finish_bound {A : Repair} (ha : RepairBound A) {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n → Fin n → ℕ) (hc : IsMetric c) (xs : List ℚ)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    IsTour n (finish A (instanceList c, xs)) ∧
    (tourCost c (finish A (instanceList c, xs)) : ℝ) ≤
      margin * lpCost (symCost c) (edgeVec n xs) := by
  obtain ⟨M, hr, hb⟩ := ha hn c hc xs hl hx
  obtain ⟨ht, hcost⟩ := shortcut_repaired (by omega : 2 ≤ n) hc hr
  exact ⟨ht, hcost.trans hb⟩

/-- The two cases of the paper's conclusion, including zero LP cost. -/
def Delivers {n : ℕ} (c : Prices n) (x : Sym2 (Fin n) → ℝ) (t : List ℕ) : Prop :=
  ∃ ht : IsTour n t, Bound (cycleCost c ht) (lpCost (realCost c) x)

theorem supplied_spec {A : Repair} (ha : RepairBound A) {n : ℕ} (hn : 3 ≤ n)
    (c : Prices n) (hc : Metric c) (xs : List ℚ)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    Delivers c (edgeVec n xs) (supplied A (input c, xs)) := by
  change Delivers c _ (finish A (normalize (input c), xs))
  rw [normalize_input]
  obtain ⟨ht, hb⟩ := finish_bound ha hn _ (intMatrix_metric hc) xs hl hx
  exact ⟨ht, unscale hn hc ht hx hb⟩

end Reservations
