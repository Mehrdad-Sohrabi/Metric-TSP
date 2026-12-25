import TourStatement
import TSPGap.Split

/-!
# From the cost-only program to the matrix formulation of Theorem 1.1

The row and cut identities adapt the argument of `Reservations.Matrix` and
`Solution.lean` in [GSTmetric] (Mehrdad-Sohrabi/Metric-TSP, Apache-2.0).
The program's output is the very list in the theorem. No conversion is added
to the runtime and the LP comparison is simultaneous over all real solutions.
-/

namespace Reservations.Poly
open MetricTSP Finset

private theorem omit_zero {n : ℕ} (i : Fin n) (f : Fin n → ℝ) (h : f i = 0) :
    (∑ j ∈ ({i} : Finset (Fin n))ᶜ, f j) = ∑ j, f j := by
  simpa only [sum_singleton, h, zero_add] using
    (Finset.sum_add_sum_compl ({i} : Finset (Fin n)) f)

theorem matrix_metric {n : ℕ} {c : Fin n → Fin n → ℚ}
    (cs : ∀ i j, c i j = c j i) (cn : ∀ i j, 0 ≤ c i j)
    (cz : ∀ i, c i i = 0) (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    Metric (n := n) (Sym2.lift ⟨c,cs⟩) := by
  refine ⟨?_, fun i => cz i, fun i j k => ct i j k⟩
  intro e
  induction e using Sym2.ind with
  | _ i j => exact cn i j

theorem matrix_lp {n : ℕ} (x : Fin n → Fin n → ℝ)
    (xs : ∀ i j, x i j = x j i) (xn : ∀ i j, 0 ≤ x i j)
    (xd : ∀ i, x i i = 0) (degrees : ∀ i, (∑ j, x i j) = 2)
    (cuts : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
       2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) : Sym2.lift ⟨x,xs⟩ ∈ TSPGap.subtourLP n := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ i j => exact xn i j
  · intro i
    rw [TSPGap.cutSum_eq_pairSum, TSPGap.pairSum, sum_singleton]
    exact (omit_zero i (x i) (xd i)).trans (degrees i)
  · intro S hS hp
    rw [TSPGap.cutSum_eq_pairSum]
    exact cuts S hS hp

theorem matrix_objective {n : ℕ} (c : Fin n → Fin n → ℚ) (x : Fin n → Fin n → ℝ)
    (cs : ∀ i j, c i j = c j i) (xs : ∀ i j, x i j = x j i) (xd : ∀ i, x i i = 0) :
    TSPGap.lpCost (realCost (n := n) (Sym2.lift ⟨c,cs⟩)) (Sym2.lift ⟨x,xs⟩) =
      (∑ i, ∑ j, (c i j : ℝ) * x i j) / 2 := by
  let C := realCost (n := n) (Sym2.lift ⟨c,cs⟩)
  let X : Sym2 (Fin n) → ℝ := Sym2.lift ⟨x,xs⟩
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_comm, TSPGap.lpCost, ← TSPGap.sum_cutSum_singleton (fun e => C e * X e)]
  refine sum_congr rfl fun i _ => ?_
  rw [TSPGap.cutSum_eq_pairSum, TSPGap.pairSum, sum_singleton]
  exact omit_zero i (fun j => (c i j : ℝ) * x i j) (by simp [xd])

theorem matrix_result {n : ℕ} {solve : MatrixInput → List ℕ} (c : Fin n → Fin n → ℚ)
    (cs : ∀ i j, c i j = c j i)
    (h : Achieves (n := n) (Sym2.lift ⟨c,cs⟩) (solve (input (n := n) (Sym2.lift ⟨c,cs⟩)))) :
    ∃ σ : Equiv.Perm (Fin n),
      solve (n, (List.finRange n).flatMap fun i => (List.finRange n).map (c i)) =
        List.ofFn (fun i => (σ i).val) ∧
      ∀ x : Fin n → Fin n → ℝ, (∀ i j, x i j = x j i) →
        (∀ i j, 0 ≤ x i j) → (∀ i, x i i = 0) → (∀ i, (∑ j, x i j) = 2) →
        (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) →
        let C := ∑ i : Fin n, (c (σ i) (σ (finRotate n i)) : ℝ)
        let L := (∑ i, ∑ j, (c i j : ℝ) * x i j) / 2
        C ≤ (1499899562692 / 1000000000000 : ℝ) * L ∧
        (0 < L → C < (1499899562692 / 1000000000000 : ℝ) * L) := by
  obtain ⟨σ,hs,hb⟩ := h
  refine ⟨σ,hs,?_⟩
  intro x xs xn xd hd hc
  have h' := hb _ (matrix_lp x xs xn xd hd hc)
  change Bound _ (TSPGap.lpCost (realCost (n := n) (Sym2.lift ⟨c,cs⟩)) (Sym2.lift ⟨x,xs⟩)) at h'
  rw [matrix_objective c x cs xs xd] at h'
  exact h'

end Reservations.Poly
