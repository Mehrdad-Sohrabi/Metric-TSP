import RecursiveTSP.Standard

/-!
Matrix and permutation formulations of the metric TSP bound.
Use real symmetric arrays rather than the project's set of LP vectors.
For each cut, take the sum over the ordered pairs leaving the shore.
The total ordered-pair objective is divided by two. A closed walk is
required to be a cycle whose tail lists every vertex exactly once.
-/

noncomputable section
namespace PaperAudit
open Finset

private theorem offDiagonalRow {n : ℕ} (i : Fin n) (f : Fin n → ℝ) (h : f i = 0) :
    (∑ j ∈ ({i} : Finset (Fin n))ᶜ, f j) = ∑ j, f j := by
  simpa only [sum_singleton, h, zero_add] using
    (Finset.sum_add_sum_compl ({i} : Finset (Fin n)) f)

theorem matrix_tour_bound {n : ℕ} (hn : 3 ≤ n)
    (c x : Fin n → Fin n → ℝ)
    (cs : ∀ i j, c i j = c j i)
    (cn : ∀ i j, 0 ≤ c i j)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (xs : ∀ i j, x i j = x j i)
    (xn : ∀ i j, 0 ≤ x i j)
    (xd : ∀ i, x i i = 0)
    (degrees : ∀ i, (∑ j, x i j) = 2)
    (cuts : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
       2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsCycle ∧ (∀ i : Fin n, w.tail.support.count i = 1) ∧
      (w.edges.map (Sym2.lift ⟨c, cs⟩)).sum ≤
        ((14999999 : ℝ) / 10000000) * ((∑ i, ∑ j, c i j * x i j) / 2) := by
  let C : Sym2 (Fin n) → ℝ := Sym2.lift ⟨c, cs⟩
  let X : Sym2 (Fin n) → ℝ := Sym2.lift ⟨x, xs⟩
  have hC : TSPGap.IsMetric C := by
    refine ⟨?_, fun i j k => ct i j k⟩
    intro e
    induction e using Sym2.ind with
    | _ i j => exact cn i j
  have hX : X ∈ TSPGap.subtourLP n := by
    refine ⟨?_, ?_, ?_⟩
    · intro e
      induction e using Sym2.ind with
      | _ i j => exact xn i j
    · intro i
      rw [TSPGap.cutSum_eq_pairSum, TSPGap.pairSum, sum_singleton]
      exact (offDiagonalRow i (x i) (xd i)).trans (degrees i)
    · intro S hS hp
      rw [TSPGap.cutSum_eq_pairSum]
      exact cuts S hS hp
  have objective : TSPGap.lpCost C X = (∑ i, ∑ j, c i j * x i j) / 2 := by
    apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    rw [mul_comm, TSPGap.lpCost, ← TSPGap.sum_cutSum_singleton (fun e => C e * X e)]
    refine sum_congr rfl fun i _ => ?_
    rw [TSPGap.cutSum_eq_pairSum, TSPGap.pairSum, sum_singleton]
    exact offDiagonalRow i (fun j => c i j * x i j) (by simp [xd])
  obtain ⟨v,w,H,cost⟩ := RecursiveTSP.metric_tsp_tour_bound hn hC hX
  refine ⟨v,w,H.isCycle,H.isHamiltonian_tail,?_⟩
  rw [objective, show (3:ℝ)/2 - 1/10^7 = 14999999/10000000 by norm_num] at cost
  exact cost

#print axioms PaperAudit.matrix_tour_bound
#check @PaperAudit.matrix_tour_bound

private theorem routeCost {n : ℕ} (c : Fin n → Fin n → ℝ) (cs : ∀ i j, c i j = c j i)
    {u v : Fin n} (w : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    ((w.support.zip w.support.tail).map (fun e => c e.1 e.2)).sum =
      (w.edges.map (Sym2.lift ⟨c, cs⟩)).sum := by
  induction w with
  | nil => rfl
  | @cons i j k adj w ih =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.edges_cons]
    conv => lhs; arg 1; arg 2; arg 2; rw [← w.cons_tail_support]
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    rfl

/-- A permutation statement with no project definitions, unordered pairs or graph
predicates in its type. The route is v followed by order. The last vertex is v. -/
theorem permutation_tour_bound {n : ℕ} (hn : 3 ≤ n)
    (c x : Fin n → Fin n → ℝ)
    (cs : ∀ i j, c i j = c j i)
    (cn : ∀ i j, 0 ≤ c i j)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (xs : ∀ i j, x i j = x j i)
    (xn : ∀ i j, 0 ≤ x i j)
    (xd : ∀ i, x i i = 0)
    (degrees : ∀ i, (∑ j, x i j) = 2)
    (cuts : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
       2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) :
    ∃ (v : Fin n) (order : List (Fin n)), order.Perm (List.finRange n) ∧
      (v :: order).getLast? = some v ∧
      (((v :: order).zip order).map (fun e => c e.1 e.2)).sum ≤
        ((14999999 : ℝ) / 10000000) * ((∑ i, ∑ j, c i j * x i j) / 2) := by
  obtain ⟨v,w,hcyc,hcount,cost⟩ :=
    matrix_tour_bound hn c x cs cn ct xs xn xd degrees cuts
  refine ⟨v,w.support.tail,?_,?_,?_⟩
  · apply List.perm_iff_count.mpr
    intro i
    rw [← SimpleGraph.Walk.support_tail_of_not_nil _ hcyc.not_nil, hcount, List.count_finRange]
  · rw [w.cons_tail_support, List.getLast?_eq_getLast_of_ne_nil w.support_ne_nil, w.getLast_support]
  · rw [w.cons_tail_support, routeCost c cs w]
    exact cost

#print axioms PaperAudit.permutation_tour_bound
#check @PaperAudit.permutation_tour_bound

end PaperAudit
