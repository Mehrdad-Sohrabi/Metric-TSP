module

public import Deterministic.Rounding
public import MetricTSP.Algorithm.HeldKarpCorrect

/-!
## Solving the LP

The second program computes the LP point itself. For a fixed input its output
satisfies the bound simultaneously for every feasible real point.
-/

@[expose] public section

namespace Reservations
open MetricTSP

def solve (A : Repair) (p : List ℕ) : List ℕ := finish A (p, heldKarpSolve p)
def optimize (A : Repair) (p : MatrixInput) : List ℕ := solve A (normalize p)

theorem solve_spec {A : Repair} (ha : RepairBound A) {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n → Fin n → ℕ) (hc : IsMetric c) :
    IsTour n (solve A (instanceList c)) ∧
    ∀ x, IsHeldKarpFeasible x →
      (tourCost c (solve A (instanceList c)) : ℝ) ≤ margin * lpCost (symCost c) x := by
  have ho := heldKarpSolve_optimal hn c hc
  obtain ⟨ht, hb⟩ := finish_bound ha hn c hc _ (length_heldKarpSolve hn c) ho.1
  exact ⟨ht, fun x hx => hb.trans (mul_le_mul_of_nonneg_left (ho.2 x hx) margin_pos.le)⟩

theorem optimize_spec {A : Repair} (ha : RepairBound A) {n : ℕ} (hn : 3 ≤ n)
    (c : Prices n) (hc : Metric c) :
    ∀ x, IsHeldKarpFeasible x → Delivers c x (optimize A (input c)) := by
  unfold optimize
  rw [normalize_input]
  obtain ⟨ht, hb⟩ := solve_spec ha hn _ (intMatrix_metric hc)
  exact fun x hx => ⟨ht, unscale hn hc ht hx (hb x hx)⟩

end Reservations
