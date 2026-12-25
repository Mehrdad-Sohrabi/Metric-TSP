import RecursiveTSP.Baseline

/-!
# Deterministic savings from LP mass

Any unit of the subtour solution can be removed before selecting a cheap
spanning tree. This is useful even for arbitrarily many cities when the cost
is concentrated on a small amount of LP mass.
-/

namespace RecursiveTSP

open Finset TSPGap

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}

/-- A vector dominated by x and retaining at least n−1 units of mass pays for a tree. -/
theorem residual_tree (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {y : Sym2 (Fin n) → ℝ} (hy : ∀ e ∈ edgeFinset n, 0 ≤ y e ∧ y e ≤ x e)
    (hmass : (n : ℝ) - 1 ≤ ∑ e ∈ edgeFinset n, y e) :
    ∃ T, IsSpanningTree n T ∧ (∑ e ∈ T, c e) ≤ lpCost c y := by
  let t := ((n : ℝ) - 1) / (∑ e ∈ edgeFinset n, y e)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < ∑ e ∈ edgeFinset n, y e := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have ht' : t ≤ 1 := (div_le_one hpos).mpr hmass
  have hle (e) (he : e ∈ edgeFinset n) : t * y e ≤ y e :=
    mul_le_of_le_one_left (hy e he).1 ht'
  have htot : ∑ e ∈ edgeFinset n, t * y e = (n : ℝ) - 1 := by
    rw [← mul_sum]
    exact div_mul_cancel₀ _ hpos.ne'
  have hp : InTreePolytope n (fun e => t * y e) := by
    refine ⟨fun e he => mul_nonneg ht (hy e he).1, htot, fun S hS => ?_⟩
    by_cases h : S = univ
    · subst S
      rw [insideEdges_univ, htot, card_univ, Fintype.card_fin]
    · calc
        _ ≤ ∑ e ∈ insideEdges S, x e := Finset.sum_le_sum fun e he =>
          (hle e (insideEdges_subset S he)).trans (hy e (insideEdges_subset S he)).2
        _ ≤ _ := by rw [sum_insideEdges_eq hx]; linarith [hx.2.2 S hS h]
  obtain ⟨T, hT, h⟩ := exists_spanningTree_le_weight (by omega) hp (fun e => -c e)
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact ⟨T, hT, h.trans (Finset.sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_left (hle e he) (hc.nonneg e))⟩

/-- Removing d before choosing the tree saves its entire cost in the tour bound. -/
theorem remove_mass (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {d : Sym2 (Fin n) → ℝ} (hd : ∀ e ∈ edgeFinset n, 0 ≤ d e ∧ d e ≤ x e)
    (hmass : (∑ e ∈ edgeFinset n, d e) ≤ 1) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 3 / 2 * lpCost c x - lpCost c d := by
  have hres : ∀ e ∈ edgeFinset n, 0 ≤ x e - d e ∧ x e - d e ≤ x e :=
    fun e he => ⟨sub_nonneg.mpr (hd e he).2, sub_le_self _ (hd e he).1⟩
  have hsum : (n : ℝ) - 1 ≤ ∑ e ∈ edgeFinset n, (x e - d e) := by
    rw [Finset.sum_sub_distrib, sum_edgeFinset_eq hx]
    exact sub_le_sub_left hmass _
  obtain ⟨T, hT, hcheap⟩ := residual_tree hn hc hx (y := fun e => x e - d e) hres hsum
  obtain ⟨v, w, hw, hcost⟩ := tour_of_tree hn hc hx hT
  have hid : lpCost c (fun e => x e - d e) = lpCost c x - lpCost c d := by
    simp only [lpCost, mul_sub, Finset.sum_sub_distrib]
  rw [hid] at hcheap
  exact ⟨v, w, hw, by linarith⟩

/-- For a chosen set of labels S, saving α times its cost uses α times its mass. -/
theorem subset_saving (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {S : Finset (Sym2 (Fin n))} (hS : S ⊆ edgeFinset n)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (hmass : α * (∑ e ∈ S, x e) ≤ 1) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧
        tourCost c w ≤ 3 / 2 * lpCost c x - α * (∑ e ∈ S, c e * x e) := by
  let d := fun e => if e ∈ S then α * x e else 0
  have hd : ∀ e ∈ edgeFinset n, 0 ≤ d e ∧ d e ≤ x e := by
    intro e _
    dsimp only [d]
    split
    · exact ⟨mul_nonneg ha (hx.1 e), mul_le_of_le_one_left (hx.1 e) ha'⟩
    · exact ⟨le_rfl, hx.1 e⟩
  have hf : (edgeFinset n).filter (fun e => e ∈ S) = S := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hS]
  have hm : (∑ e ∈ edgeFinset n, d e) ≤ 1 := by
    unfold d
    rw [← Finset.sum_filter, hf, ← Finset.mul_sum]
    exact hmass
  have hid : lpCost c d = α * (∑ e ∈ S, c e * x e) := by
    simp only [lpCost, d, mul_ite, mul_zero]
    rw [← Finset.sum_filter, hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [← hid]
  exact remove_mass hn hc hx hd hm

/-- There is no size restriction when all cost lies on at most ten million
units of LP mass. Edges outside the set can have arbitrary total mass. -/
theorem concentrated_cost (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {S : Finset (Sym2 (Fin n))} (hS : S ⊆ edgeFinset n)
    (hmass : (∑ e ∈ S, x e) ≤ 10000000)
    (hall : (∑ e ∈ S, c e * x e) = lpCost c x) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1e-7) * lpCost c x := by
  obtain ⟨v, w, hw, hcost⟩ := subset_saving hn hc hx hS (α := 1e-7)
    (by norm_num) (by norm_num) (by linarith)
  rw [hall] at hcost
  exact ⟨v, w, hw, by linarith⟩

/-- The two-vertex cut bounds a single LP coordinate by one. -/
theorem coordinate_le_one (hn : 3 ≤ n) (hx : x ∈ subtourLP n)
    {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n) : x e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [edgeFinset] using he
    let U : Finset (Fin n) := {u, v}
    have hcard : U.card = 2 := by simp [U, huv]
    have hne : U ≠ univ := by
      intro h
      rw [h, card_univ, Fintype.card_fin] at hcard
      omega
    have hi : s(u,v) ∈ insideEdges U := by simp [insideEdges, he, U]
    have hh := single_le_sum (f := x) (fun e _ => hx.1 e) hi
    rw [sum_insideEdges_eq hx, hcard] at hh
    push_cast at hh
    linarith [hx.2.2 U (by simp [U]) hne]

/-- A cardinality version, counting only the edges paying positive LP cost. -/
theorem sparse_cost (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : ((edgeFinset n).filter fun e => 0 < c e * x e).card ≤ 10000000) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1e-7) * lpCost c x := by
  let S := (edgeFinset n).filter fun e => 0 < c e * x e
  have hS : S ⊆ edgeFinset n := filter_subset _ _
  apply concentrated_cost hn hc hx hS
  · calc
      _ ≤ ∑ _e ∈ S, (1 : ℝ) := sum_le_sum fun _ he => coordinate_le_one hn hx (hS he)
      _ = (S.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (show S.card ≤ 10000000 from hs)
  · apply Finset.sum_subset hS
    intro e he he'
    exact le_antisymm (le_of_not_gt fun hpos => he' (mem_filter.mpr ⟨he, hpos⟩))
      (mul_nonneg (hc.nonneg e) (hx.1 e))

end RecursiveTSP
