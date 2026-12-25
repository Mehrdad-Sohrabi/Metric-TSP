module

public import Deterministic.SelectionTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! ## The zero LP branch of Section 2 -/

@[expose] public section

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM

def cityOrder (p : MatrixInput) : List ℕ := baseline (normalize p)

theorem cityOrder_tour {n : ℕ} (c : Prices n) : IsTour n (cityOrder (input c)) := by
  have ht : (table c).length = n * n := by
    simp only [table, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  have hcap : n ≤ (normalize (input c)).length := by
    simpa only [normalize, input, List.length_cons, List.length_map, ht] using
      (Nat.le_mul_self n).trans (Nat.le_succ _)
  change (List.range (min (normalize (input c)).length n)).Perm (List.range n)
  rw [Nat.min_eq_right hcap]

theorem real_metric {n : ℕ} {c : Prices n} (hc : Metric c) :
    IsMetricCost (realCost c) := by
  refine ⟨fun e => Rat.cast_nonneg.mpr (hc.nonneg e), ?_⟩
  intro i j k
  unfold realCost
  exact_mod_cast hc.triangle i j k

theorem zero_machine :
    Machine matrixEncoding natEncoding cityOrder ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Prices n, Metric c →
      ∀ x, IsHeldKarpFeasible x → lpCost (realCost c) x = 0 →
        Delivers c x (cityOrder (input c)) := by
  refine ⟨compile (baseline_poly.comp normalize_poly), ?_⟩
  intro n _ c hc x hx hz
  refine ⟨cityOrder_tour c, ?_⟩
  have h : cycleCost c (cityOrder_tour c) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hd : realCost c s(i,i) = 0 := by simp [realCost, hc.diag]
      exact zero_metric (real_metric hc) hx hz hd
  simp [Bound, h, hz]

end Reservations
