import TSPGap.KruskalTree
import RecursiveTSP.Baseline
import RecursiveTSP.Budget

/-!
# The price defect on a metric subtour solution

A finite level-set argument replaces integration. All sets in the
decomposition are computed from the costs and the LP point. Ties belong to
the high set. The root cell is charged its full cut, even when it equals V.
-/

noncomputable section

namespace RecursiveTSP.Price

open Finset TSPGap Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
/-- Strictly cheaper edges. -/
def low (c : Sym2 (Fin n) → ℝ) (t : ℝ) := (edgeFinset n).filter (fun e => c e < t)

theorem low_subset (c : Sym2 (Fin n) → ℝ) (t : ℝ) : low c t ⊆ edgeFinset n :=
  filter_subset _ _

/-- Edges whose endpoints are in the same cell. -/
def withinCells (F : Finset (Sym2 (Fin n))) :=
  (univ : Finset (edgeGraph F).ConnectedComponent).biUnion (fun C => insideEdges (compVerts C))

theorem withinCells_subset (F : Finset (Sym2 (Fin n))) : withinCells F ⊆ edgeFinset n := by
  intro e he
  obtain ⟨C, -, hC⟩ := mem_biUnion.mp he
  exact insideEdges_subset (compVerts C) hC

theorem subset_withinCells {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edgeFinset n) :
    F ⊆ withinCells F := by
  intro e he
  obtain ⟨C, hC⟩ := exists_mem_insideEdges_compVerts hF he
  exact mem_biUnion.mpr ⟨C, mem_univ _, hC⟩

/-- `g` in (4). -/
def cellCharge (x : Sym2 (Fin n) → ℝ) (r : Fin n) (S : Finset (Fin n)) : ℝ :=
  cutSum x S - (if r ∈ S then 0 else 2)

theorem cellCharge_nonneg (hx : x ∈ subtourLP n) (r : Fin n)
    {S : Finset (Fin n)} (hne : S.Nonempty) : 0 ≤ cellCharge x r S := by
  unfold cellCharge
  split
  · rw [sub_zero]
    exact sum_nonneg (fun e _ => hx.1 e)
  · rename_i hr
    exact sub_nonneg.mpr (hx.2.2 S hne (by rintro rfl; exact hr (mem_univ _)))

theorem sum_cellCharge (hx : x ∈ subtourLP n) (r : Fin n)
    (F : Finset (Sym2 (Fin n))) :
    (∑ e ∈ withinCells F, x e) +
      (∑ C : (edgeGraph F).ConnectedComponent, cellCharge x r (compVerts C))/2 =
      (n : ℝ) - (numComp F - 1 : ℝ) := by
  have hpr : (∑ C : (edgeGraph F).ConnectedComponent,
      (if r ∈ compVerts C then (0 : ℝ) else 2)) = 2*(numComp F - 1 : ℝ) := by
    calc
      _ = ∑ C : (edgeGraph F).ConnectedComponent,
          (2 - (if (edgeGraph F).connectedComponentMk r = C then 2 else (0 : ℝ))) := by
        apply sum_congr rfl
        intro C _
        by_cases h : (edgeGraph F).connectedComponentMk r = C <;>
          simp [mem_compVerts, h]
      _ = _ := by
        simp [sum_sub_distrib, numComp]
        ring
  unfold withinCells cellCharge
  rw [sum_biUnion (pairwiseDisjoint_insideEdges_compVerts F)]
  simp_rw [sum_insideEdges_eq hx]
  rw [sum_sub_distrib, sum_sub_distrib, hpr, ← Nat.cast_sum, sum_card_compVerts, ← sum_div]
  ring

/-- The high mass minus the residual tree rank. -/
def defect (c x : Sym2 (Fin n) → ℝ) (t : ℝ) : ℝ :=
  (∑ e ∈ levelSet c t, x e) - (numComp (low c t) - 1 : ℝ)

theorem high_eq (c : Sym2 (Fin n) → ℝ) (t : ℝ) :
    levelSet c t = edgeFinset n \ low c t := by
  ext e
  simp only [mem_levelSet, mem_sdiff, low, mem_filter]
  rw [← not_lt]; tauto

/-- Equation (4) for the actual threshold components. -/
theorem threshold_defect (hx : x ∈ subtourLP n) (r : Fin n)
    (c : Sym2 (Fin n) → ℝ) (t : ℝ) :
    defect c x t =
      (∑ C : (edgeGraph (low c t)).ConnectedComponent, cellCharge x r (compVerts C))/2 +
      ∑ e ∈ withinCells (low c t) \ low c t, x e := by
  unfold defect
  rw [high_eq, sum_sdiff_eq_sub (low_subset c t),
    sum_sdiff_eq_sub (subset_withinCells (low_subset c t)), sum_edgeFinset_eq hx]
  linarith only [sum_cellCharge hx r (low c t)]

theorem defect_nonneg (hx : x ∈ subtourLP n) (r : Fin n)
    (c : Sym2 (Fin n) → ℝ) (t : ℝ) : 0 ≤ defect c x t := by
  rw [threshold_defect hx r]
  exact add_nonneg (div_nonneg (sum_nonneg (fun C _ =>
    cellCharge_nonneg hx r (compVerts_nonempty C))) (by norm_num))
    (sum_nonneg (fun e _ => hx.1 e))

/-- If a vertex is outside the root cell, that cell alone contributes
at least one to the defect. -/
theorem defect_ge_one {t : ℝ} (hx : x ∈ subtourLP n) {r v : Fin n}
    (hd : ¬ (edgeGraph (low c t)).Reachable r v) : 1 ≤ defect c x t := by
  let F := low c t
  let R := (edgeGraph F).connectedComponentMk r
  have hr : r ∈ compVerts R := mem_compVerts.mpr rfl
  have hv : v ∉ compVerts R := by
    intro hv
    exact hd (SimpleGraph.ConnectedComponent.exact (mem_compVerts.mp hv).symm)
  have hc : 2 ≤ cellCharge x r (compVerts R) := by
    rw [cellCharge, ite_eq_left hr, sub_zero]
    exact hx.2.2 _ ⟨r, hr⟩ (fun he => hv (he.symm ▸ mem_univ v))
  have hcs := hc.trans (single_le_sum (f := fun C : (edgeGraph F).ConnectedComponent =>
      cellCharge x r (compVerts C))
    (fun C _ => cellCharge_nonneg hx r (compVerts_nonempty C)) (mem_univ R))
  rw [threshold_defect hx r]
  exact le_add_of_le_of_nonneg (by linarith only [hcs]) (sum_nonneg (fun e _ => hx.1 e))


/-- A minimum cost Kruskal tree is maximal in each strict sublevel set.
This includes the first price and accounts for all ties together. -/
theorem low_rank {T : Finset (Sym2 (Fin n))} (hT : IsKruskal (-c) T) (t : ℝ) :
    ((T ∩ low c t).card : ℝ) = n - numComp (low c t) := by
  by_cases h : (low c t).Nonempty
  · obtain ⟨a, ha, hmax⟩ := exists_max_image (low c t) c h
    have hl : low c t = levelSet (-c) (-c a) := by
      ext e
      rw [mem_levelSet, Pi.neg_apply, neg_le_neg_iff]
      exact ⟨fun he => ⟨(mem_filter.mp he).1, hmax e he⟩,
        fun he => mem_filter.mpr ⟨he.1, he.2.trans_lt (mem_filter.mp ha).2⟩⟩
    rw [hl]
    exact card_inter_levelSet hT _
  · have h0 : low c t = ∅ := not_nonempty_iff_eq_empty.mp h
    have hac := isAcyclic_of_subset (A := ∅) (empty_subset T)
      (isAcyclic_edgeGraph_of_isSpanningTree hT.1)
    have hcomp := card_add_numComp_of_isAcyclic (empty_subset _) hac
    rw [card_empty, zero_add] at hcomp
    rw [h0, inter_empty, hcomp, card_empty, Nat.cast_zero, sub_self]

theorem high_rank {T : Finset (Sym2 (Fin n))} (hn : 1 ≤ n)
    (hT : IsKruskal (-c) T) (t : ℝ) :
    ((T.filter (fun e => t ≤ c e)).card : ℝ) = (numComp (low c t) : ℝ) - 1 := by
  have hl : T.filter (fun e => ¬ t ≤ c e) = T ∩ low c t := by
    ext e
    simp only [mem_filter, mem_inter, low, not_le]
    exact ⟨fun he => ⟨he.1, subset_edgeFinset_of_isSpanningTree hT.1 he.1, he.2⟩,
      fun he => ⟨he.1, he.2.2⟩⟩
  have hcard := card_filter_add_card_filter_not (s := T) (fun e => t ≤ c e)
  rw [hl, hT.1.2.1] at hcard
  have heq := congrArg (Nat.cast : ℕ → ℝ) hcard
  rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one, low_rank hT t] at heq
  linarith

/-- Finite layer cake. The weights are consecutive differences of prices,
starting at zero. An extra test threshold can freely be added to S. -/
theorem finite_layers (S : Finset ℝ) (hS : ∀ s ∈ S, 0 ≤ s) :
    ∃ w : ℝ → ℝ, (∀ t ∈ S, 0 ≤ w t) ∧
      ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = s := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a S hlt ih =>
    have ha : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have ha0 := hS a (mem_insert_self _ _)
    obtain ⟨w, hw, hs⟩ := ih (fun s h => hS s (mem_insert_of_mem h))
    have hsum : (∑ t ∈ S, w t) ≤ a := by
      by_cases hn : S.Nonempty
      · have hm := hs (S.max' hn) (max'_mem _ _)
        have hh : (∑ t ∈ S, w t) = S.max' hn := by
          refine Eq.trans ?_ hm
          apply sum_congr rfl
          exact fun t ht => (ite_eq_left (le_max' S t ht)).symm
        rw [hh]
        exact (hlt _ (max'_mem _ _)).le
      · simpa [not_nonempty_iff_eq_empty.mp hn] using ha0
    let f : ℝ → ℝ := fun t => if t = a then a - ∑ j ∈ S, w j else w t
    have hf : ∀ t ∈ S, f t = w t := by
      intro t ht
      exact ite_eq_right (hlt _ ht).ne
    have hfa : f a = a - ∑ j ∈ S, w j := ite_eq_left rfl
    refine ⟨f, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with h | h
      · rw [h, hfa]; exact sub_nonneg.mpr hsum
      · rw [hf t h]; exact hw t h
    · intro s h
      rw [sum_insert ha, hfa]
      rcases mem_insert.mp h with h | h
      · subst s
        have h' : (∑ t ∈ S, if t ≤ a then f t else 0) = ∑ t ∈ S, w t := by
          apply sum_congr rfl
          intro t ht
          rw [ite_eq_left (hlt _ ht).le, hf _ ht]
        rw [h', ite_eq_left le_rfl, sub_add_cancel]
      · rw [ite_eq_right (not_le.mpr (hlt _ h)), zero_add]
        refine Eq.trans ?_ (hs _ h)
        exact sum_congr rfl (fun t ht => by rw [hf t ht])

/-- Exchange the layer sum with the sum over labels. -/
theorem layer_sum {E : Finset (Sym2 (Fin n))} {S : Finset ℝ} {w : ℝ → ℝ}
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = s)
    (hc : ∀ e ∈ E, c e ∈ S) (y : Sym2 (Fin n) → ℝ) :
    (∑ t ∈ S, w t * ∑ e ∈ E.filter (fun e => t ≤ c e), y e) =
      ∑ e ∈ E, c e * y e := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun e he => ?_)
  calc
    _ = (∑ t ∈ S, if t ≤ c e then w t else 0) * y e := by
      rw [sum_mul]
      refine sum_congr rfl (fun t _ => ?_)
      split <;> simp
    _ = _ := by rw [hs _ (hc e he)]

/-- Exact finite counterpart of ∫ G = L - M. -/
theorem layer_defect {T : Finset (Sym2 (Fin n))} {S : Finset ℝ} {w : ℝ → ℝ}
    (hn : 1 ≤ n) (hT : IsKruskal (-c) T)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = s)
    (hc : ∀ e ∈ edgeFinset n, c e ∈ S) (x : Sym2 (Fin n) → ℝ) :
    (∑ t ∈ S, w t * defect c x t) = lpCost c x - ∑ e ∈ T, c e := by
  have hTc : ∀ e ∈ T, c e ∈ S := fun e he =>
    hc e (subset_edgeFinset_of_isSpanningTree hT.1 he)
  have ht := layer_sum hs hTc (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at ht
  simp only [defect, ← high_rank hn hT, mul_sub, sum_sub_distrib, levelSet]
  rw [ht, layer_sum hs hc, lpCost]

/-- If the threshold graph is disconnected at price a, one unit of
defect persists throughout every layer at or below a. -/
theorem bottleneck_saving {T : Finset (Sym2 (Fin n))} (hT : IsKruskal (-c) T)
    (hc : ∀ e, 0 ≤ c e) (hx : x ∈ subtourLP n) {a : ℝ} (ha : 0 ≤ a)
    {r v : Fin n} (hd : ¬ (edgeGraph (low c a)).Reachable r v) :
    (∑ e ∈ T, c e) + a ≤ lpCost c x := by
  let S := insert a ((edgeFinset n).image c)
  have hS : ∀ s ∈ S, 0 ≤ s := by
    intro s hs
    rcases mem_insert.mp hs with h | h
    · exact h.symm ▸ ha
    · obtain ⟨e, -, rfl⟩ := mem_image.mp h
      exact hc e
  obtain ⟨w, hw, hs⟩ := finite_layers S hS
  have hmem : ∀ e ∈ edgeFinset n, c e ∈ S :=
    fun e he => mem_insert_of_mem (mem_image_of_mem _ he)
  have hle : (∑ t ∈ S, if t ≤ a then w t else 0) ≤ ∑ t ∈ S, w t * defect c x t := by
    refine sum_le_sum (fun t ht => ?_)
    split
    · rename_i h
      have hsub : low c t ⊆ low c a := by
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans_le h⟩
      have hdisc : ¬ (edgeGraph (low c t)).Reachable r v :=
        fun hr => hd (hr.mono (edgeGraph_mono hsub))
      exact le_mul_of_one_le_right (hw _ ht) (defect_ge_one hx hdisc)
    · exact mul_nonneg (hw _ ht) (defect_nonneg hx r c t)
  rw [hs a (mem_insert_self _ _), layer_defect (Fin.pos r) hT hs hmem x] at hle
  linarith

/-- Every Kruskal edge has price at most the saving L-M. -/
theorem mst_edge_bound {T : Finset (Sym2 (Fin n))} (hT : IsKruskal (-c) T)
    (hc : ∀ e, 0 ≤ c e) (hx : x ∈ subtourLP n) {e : Sym2 (Fin n)} (he : e ∈ T) :
    (∑ f ∈ T, c f) + c e ≤ lpCost c x := by
  have hn : 1 ≤ n := Fin.pos (Classical.choice hT.1.2.2.nonempty)
  have hdisc : ∃ r v : Fin n, ¬ (edgeGraph (low c (c e))).Reachable r v := by
    by_contra! hcon
    have heq : (edgeGraph (low c (c e))).Reachable = (edgeGraph T).Reachable := by
      funext r v
      exact propext (iff_of_true (hcon r v) (hT.1.2.2.preconnected r v))
    have hcount := card_add_numComp_of_isAcyclic (subset_edgeFinset_of_isSpanningTree hT.1)
      (isAcyclic_edgeGraph_of_isSpanningTree hT.1)
    rw [hT.1.2.1] at hcount
    have hone : numComp (low c (c e)) = 1 := (numComp_eq_of_reachable_eq heq).trans (by omega)
    have hnum := high_rank hn hT (c e)
    rw [hone, Nat.cast_one, sub_self, Nat.cast_eq_zero, card_eq_zero] at hnum
    have hmem : e ∈ T.filter (fun f => c e ≤ c f) := mem_filter.mpr ⟨he, le_rfl⟩
    rw [hnum] at hmem
    exact notMem_empty _ hmem
  obtain ⟨r, v, hd⟩ := hdisc
  exact bottleneck_saving hT hc hx (hc e) hd

/-- A sufficient condition for the requested saving in every dimension.
No hypothesis on the sampled tree, joins or removal procedure is needed. -/
theorem tour_of_threshold_disconnect (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {r v : Fin n} (hd : ¬ (edgeGraph (low c (1e-7 * lpCost c x))).Reachable r v) :
    ∃ (u : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk u u),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (3 / 2 - 1e-7) * lpCost c x := by
  have hL : 0 ≤ lpCost c x := sum_nonneg (fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e))
  obtain ⟨T, hT⟩ := exists_isKruskal (by omega : 2 ≤ n) (-c)
  have h := bottleneck_saving hT hc.nonneg hx (by positivity) hd
  exact cheap_tree hn hc hx hT.1 (by linarith)

end RecursiveTSP.Price
