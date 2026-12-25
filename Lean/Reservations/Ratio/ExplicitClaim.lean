import Reservations.CloudRatioFinal

/-!
The tour claim with all metric and LP hypotheses expanded. The
only conventions needed to read this statement are the indexing
of cities from zero and the cyclic permutation finRotate.
-/
open Finset

theorem explicit_metric_tsp_bound {n : ℕ} (hn : 3 ≤ n)
    (c x : Fin n → Fin n → ℝ)
    (cost_symm : ∀ i j, c i j = c j i)
    (cost_nonneg : ∀ i j, 0 ≤ c i j)
    (zero_diag : ∀ i, c i i = 0)
    (triangle : ∀ i j k, c i k ≤ c i j + c j k)
    (mass_symm : ∀ i j, x i j = x j i)
    (mass_nonneg : ∀ i j, 0 ≤ x i j)
    (no_loops : ∀ i, x i i = 0)
    (degrees : ∀ i, (∑ j, x i j) = 2)
    (cuts : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) :
    ∃ σ : Equiv.Perm (Fin n),
      let lp := (∑ i, ∑ j, c i j * x i j) / 2
      let tour := ∑ i, c (σ i) (σ (finRotate n i))
      tour ≤ (1.499899562692 : ℝ) * lp ∧
        (0 < lp → tour < (1.499899562692 : ℝ) * lp) := by
  rw [show (1.499899562692 : ℝ) = 1499899562692 / 1000000000000 by norm_num]
  exact Reservations.Manuscript.manuscript_matrix_verified hn c x
    ⟨cost_symm,cost_nonneg,zero_diag,triangle⟩
    ⟨mass_symm,mass_nonneg,no_loops,degrees,cuts⟩

theorem all_sizes_strict :
    Reservations.Statement.Ratio Set.univ < (1.499899562692 : ℝ) := by
  rw [show (1.499899562692 : ℝ) = 1499899562692 / 1000000000000 by norm_num]
  exact Reservations.Manuscript.integrality_ratio_verified

#print axioms explicit_metric_tsp_bound
#print axioms all_sizes_strict
