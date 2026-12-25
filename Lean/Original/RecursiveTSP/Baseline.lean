import TSPGap.ScaledMarginals

/-!
# The deterministic branch and the bound depending on the number of cities

The spanning-tree and join polyhedra, Euler's theorem, and shortcutting
are from Troy Lee's TSPGap, in Mahdi JafariRaviz's Lean 4.36 port.
The bound applies to every feasible real LP vector, including one of cost zero.
-/

namespace RecursiveTSP

open Finset TSPGap

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}

/-- The vector x/2 covers every O-odd cut for every even terminal set O. -/
theorem half_feasible (hx : x ∈ subtourLP n) {O : Finset (Fin n)} (hO : Even O.card) :
    OJoinFeasible O (fun e => x e / 2) := by
  refine ⟨fun e => div_nonneg (hx.1 e) (by norm_num), fun S hodd => ?_⟩
  have hS : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, empty_inter, card_empty, Nat.odd_iff] at hodd
    omega
  have hV : S ≠ univ := by
    rintro rfl
    rw [univ_inter] at hodd
    exact (Nat.not_odd_iff_even.mpr hO) hodd
  rw [← Finset.sum_div]
  change 1 ≤ cutSum x S / 2
  linarith [hx.2.2 S hS hV]

/-- Parity correction at half the cost of the LP point, with arbitrary nonnegative prices. -/
theorem half_join (hx : x ∈ subtourLP n) {O : Finset (Fin n)} (hO : Even O.card)
    (hc : ∀ e, 0 ≤ c e) :
    ∃ J : Finset (Sym2 (Fin n)), (∀ e ∈ J, ¬ e.IsDiag) ∧ IsJoin O J ∧
      (∑ e ∈ J, c e) ≤ lpCost c x / 2 := by
  obtain ⟨J, hJ, hpar, hcost⟩ :=
    exists_join_le_of_feasible hc hO (half_feasible hx hO)
  refine ⟨J, hJ, hpar, hcost.trans_eq ?_⟩
  simp only [lpCost, ← mul_div_assoc, Finset.sum_div]

/-- A tree of cost C gives a Hamiltonian cycle of cost at most C + L/2. -/
theorem tour_of_tree (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {T : Finset (Sym2 (Fin n))} (hT : IsSpanningTree n T) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (∑ e ∈ T, c e) + lpCost c x / 2 := by
  classical
  obtain ⟨J, hJ, hpar, hcost⟩ := half_join hx (even_card_oddVerts T hT.1) hc.nonneg
  have hev : ∀ v, Even (degreeIn T v + degreeIn J v) := by
    intro v
    have hp : Odd (degreeIn J v) ↔ Odd (degreeIn T v) := by
      have hm : v ∈ oddVerts J ↔ v ∈ oddVerts T := by rw [show oddVerts J = _ from hpar]
      simpa only [oddVerts, mem_filter, mem_univ, true_and] using hm
    rw [Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hp]
  obtain ⟨v, W, hcover, hwalk⟩ := exists_spanning_closed_walk (c := c) hT hJ hev
  obtain ⟨w, hham, hshort⟩ := exists_hamiltonianCycle_le_of_spanning_walk hc hn W hcover
  exact ⟨v, w, hham, hshort.trans (hwalk.trans (add_le_add le_rfl hcost))⟩

/-- Sufficient tree saving, with no upper bound on the number of cities. -/
theorem cheap_tree (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {T : Finset (Sym2 (Fin n))} (hT : IsSpanningTree n T)
    (hcheap : (∑ e ∈ T, c e) ≤ (1 - 1e-7) * lpCost c x) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1e-7) * lpCost c x := by
  obtain ⟨v, w, hw, hcost⟩ := tour_of_tree hn hc hx hT
  exact ⟨v, w, hw, by linarith⟩

/-- Negating costs converts the maximum-weight Kruskal guarantee to a minimum-cost bound. -/
theorem scaled_tree (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ) (hx : x ∈ subtourLP n) :
    ∃ T, IsSpanningTree n T ∧ (∑ e ∈ T, c e) ≤ (1 - 1 / (n : ℝ)) * lpCost c x := by
  obtain ⟨T, hT, h⟩ := exists_spanningTree_le_weight (by omega)
    (scaled_inTreePolytope hn hx) (fun e => -c e)
  refine ⟨T, hT, ?_⟩
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  refine h.trans_eq ?_
  rw [lpCost, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _

/-- An unconditional n-dependent saving for all n ≥ 3. -/
theorem finite_bound (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1 / (n : ℝ)) * lpCost c x := by
  obtain ⟨T, hT, hscaled⟩ := scaled_tree hn c hx
  obtain ⟨v, w, hw, hcost⟩ := tour_of_tree hn hc hx hT
  exact ⟨v, w, hw, by linarith⟩

/-- The requested numerical bound for all instances on at most ten million cities. -/
theorem ten_million (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hsmall : n ≤ 10000000) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1e-7) * lpCost c x := by
  obtain ⟨v, w, hw, hcost⟩ := finite_bound hn hc hx
  have hL : 0 ≤ lpCost c x := Finset.sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : (n : ℝ) ≤ 10000000 := by exact_mod_cast hsmall
  have hg : (1e-7 : ℝ) ≤ 1 / (n : ℝ) := by
    rw [le_div_iff₀ hn']
    linarith
  exact ⟨v, w, hw, hcost.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hg _) hL)⟩

end RecursiveTSP
