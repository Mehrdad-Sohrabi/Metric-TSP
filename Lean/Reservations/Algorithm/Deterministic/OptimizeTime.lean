module

public import Deterministic.SuppliedTime
public import Deterministic.Solve
import MetricTSP.Algorithm.HeldKarpPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
## Runtime without a supplied LP edge vector

The LP is computed using the verified compact formulation and the ellipsoid
algorithm. Both machines use binary input and deterministic transition rules.
-/

@[expose] public section

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM

def lpVector (p : MatrixInput) : List ℚ := heldKarpSolve (normalize p)

theorem lpVector_poly : ComputableInPolyTime lpVector matrixEncoding vectorEncoding :=
  heldKarpSolve_polyTime.comp normalize_poly

/-- The LP subroutine needs no reservation routine. Its optimality is stated
for the original, unscaled rational costs and all real feasible points. -/
theorem lp_machine :
    Machine matrixEncoding vectorEncoding lpVector ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Prices n, Metric c →
      (lpVector (input c)).length = (edgePairs n).length ∧
      IsHeldKarpOptimal (realCost c) (edgeVec n (lpVector (input c))) := by
  refine ⟨compile lpVector_poly, ?_⟩
  intro n hn c hc
  unfold lpVector
  rw [normalize_input]
  have ho := heldKarpSolve_optimal hn _ (intMatrix_metric hc)
  refine ⟨length_heldKarpSolve hn _, ho.1, ?_⟩
  intro y hy
  have h := ho.2 y hy
  rw [lpCost_scaled hc, lpCost_scaled hc] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (multiplier_pos _))

theorem optimize_poly {A : Repair} (ha : RepairPoly A) :
    ComputableInPolyTime (optimize A) matrixEncoding natEncoding :=
  (finish_poly ha).comp (normalize_poly.prod lpVector_poly)

theorem optimize_machine_spec {A : Repair} (htime : RepairPoly A) (hcost : RepairBound A) :
    Machine matrixEncoding natEncoding (optimize A) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Prices n, Metric c →
      ∀ x, IsHeldKarpFeasible x → Delivers c x (optimize A (input c)) :=
  ⟨compile (optimize_poly htime), fun hn c hc => optimize_spec hcost hn c hc⟩

end Reservations
