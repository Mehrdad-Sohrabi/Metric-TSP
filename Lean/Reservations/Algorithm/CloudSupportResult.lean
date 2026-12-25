import CloudSupportContest
import MatrixStatement

/-!
# Reduction of the matrix algorithm to fully supported continuation rows

The polynomial-time and pricing premises on the continuation are explicit.
The computed Held–Karp optimum may itself have arbitrarily many zeros.
There is one output list for all real feasible comparators.
-/
namespace Reservations.Paper.Spread
open MetricTSP Turing Turing.MultiTapeTM Finset
set_option maxHeartbeats 3200000

def solveMetric (more : More) (p : MatrixInput) : List ℕ :=
  solvePoint more (p,lpVector p)

theorem solveMetric_poly {more : More} (time : ComputableInPolyTime more batchEncoding toursEncoding) :
    ComputableInPolyTime (solveMetric more) matrixEncoding natEncoding :=
  (solvePoint_poly time).comp (ComputableInPolyTime.id'.prod lpVector_poly)

theorem realizes {more : More} (rows : Outstanding more) {n : ℕ} (hn : 3 ≤ n)
    (d : Prices n) (hd : Metric d) : Poly.Achieves d (solveMetric more (input d)) := by
  obtain ⟨hl,hopt⟩ := lp_machine.2 hn d hd
  obtain ⟨ht,hcost⟩ := solvePoint_delivers rows hn hd hl hopt.1
  exact Poly.achieves_of_optimum hn ht hopt hcost

theorem polynomial_time (more : More)
    (time : ComputableInPolyTime more batchEncoding toursEncoding)
    (rows : Outstanding more) :
    (∃ cert : TM2ComputableInPolyTime matrixEncoding natEncoding (solveMetric more),
      ∀ i, Finite (cert.tm.Γ i)) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Fin n → Fin n → ℚ,
      (∀ i j, c i j = c j i) → (∀ i j, 0 ≤ c i j) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ σ : Equiv.Perm (Fin n),
        solveMetric more (n, (List.finRange n).flatMap fun i => (List.finRange n).map (c i)) =
          List.ofFn (fun i => (σ i).val) ∧
        ∀ x : Fin n → Fin n → ℝ, (∀ i j, x i j = x j i) →
          (∀ i j, 0 ≤ x i j) → (∀ i, x i i = 0) → (∀ i, (∑ j, x i j) = 2) →
          (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) →
          let C := ∑ i : Fin n, (c (σ i) (σ (finRotate n i)) : ℝ)
          let L := (∑ i, ∑ j, (c i j : ℝ) * x i j) / 2
          C ≤ (1499899562692 / 1000000000000 : ℝ) * L ∧
          (0 < L → C < (1499899562692 / 1000000000000 : ℝ) * L) := by
  refine ⟨compile (solveMetric_poly time),?_⟩
  intro n hn c cs cn cd ct
  exact Poly.matrix_result (solve := solveMetric more) c cs
    (realizes rows hn _ (Poly.matrix_metric cs cn cd ct))

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.polynomial_time
