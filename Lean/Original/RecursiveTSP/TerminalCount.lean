import RecursiveTSP.VertexPayments

/-!
# Combining the incidence and leaf bounds

Every block with three or more terminals uses its single-vertex charges
and its shared vertices. Other blocks cost two units each. If there is
only one shared vertex, the second unit may be paid by the leaf cut.
The count of shared incidences applies simultaneously to all components.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) (D : Decomposition R.graph q.survive)
  {J : Finset (Shore n)}

private theorem pay_block (f : Shore n → ℝ)
    (nn : ∀ U ∈ q.survive, 0 ≤ f U) (hl : ∀ U ∈ q.survive, q.loss U ≤ f U)
    (hJ : J ∈ D.blocks) (hf : Biconnected R.graph J → ∀ U ∈ D.single J,
      U ∉ q.ordinary → 0.8 ≤ f U) :
    0.8 * (((J \ q.ordinary).card - 2 : ℕ) : ℝ) + 1.6 ≤
      0.8 * (D.shared J).card + (∑ U ∈ D.single J, f U) + q.leafGap D J +
      (if J ∈ D.small q.ordinary then 1.6 else 0) := by
  have hgap := q.leaf_gap_nn D J
  have hnn : 0 ≤ ∑ U ∈ D.single J, f U :=
    sum_nonneg fun U hu => nn _ (D.single_sub hJ hu)
  have hs : 0 ≤ (0.8 : ℝ) * (D.shared J).card := by positivity
  by_cases hsm : J ∈ D.small q.ordinary
  · rw [ite_eq_left hsm,Nat.sub_eq_zero_of_le (mem_filter.mp hsm).2.2,Nat.cast_zero]
    linarith
  rw [ite_eq_right hsm]
  by_cases ht : (J \ q.ordinary).card ≤ 2
  · rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero]
    have hn : D.shared J ≠ ∅ := fun he => hsm (mem_filter.mpr ⟨hJ,he,ht⟩)
    have h₀ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    by_cases hone : (D.shared J).card = 1
    · have hsum : q.lost D J ≤ ∑ U ∈ D.single J, f U :=
        sum_le_sum fun U hu => hl U (D.single_sub hJ hu)
      rw [hone,Nat.cast_one]
      by_cases hu : q.underfunded D J
      · rw [leafGap,ite_eq_left ⟨hone,hu⟩]
        linarith
      · have hh : 0.8 ≤ q.lost D J := not_lt.mp hu
        linarith
    · have hh : (2 : ℝ) ≤ (D.shared J).card := by
        exact_mod_cast (show 2 ≤ (D.shared J).card by omega)
      linarith
  have hb : Biconnected R.graph J := (D.cases J hJ).resolve_left fun h =>
    ht ((card_le_card sdiff_subset).trans h.1.le)
  have hcard : (J \ q.ordinary).card ≤ (D.shared J).card + (D.single J \ q.ordinary).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro U hU
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hU
    by_cases h : 2 ≤ D.degree U
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,not_le.mp h⟩,ho⟩)
  have hf' : ∑ _ ∈ D.single J \ q.ordinary, (0.8 : ℝ) ≤
      ∑ U ∈ D.single J, f U := by
    refine (sum_le_sum (s := D.single J \ q.ordinary)
      (fun U hu => hf hb U (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ hu _ => nn _ (D.single_sub hJ hu))
  rw [sum_const,nsmul_eq_mul] at hf'
  have hcard' : ((J \ q.ordinary).card : ℝ) ≤
      ((D.shared J).card : ℝ) + ((D.single J \ q.ordinary).card : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub (show 2 ≤ (J \ q.ordinary).card by omega),Nat.cast_ofNat]
  linarith only [hf',hcard',hgap]

theorem paid_terminals (hx : x ∈ subtourLP n)
    (f : Shore n → ℝ) (nn : ∀ U ∈ q.survive, 0 ≤ f U)
    (hl : ∀ U ∈ q.survive, q.loss U ≤ f U)
    (hf : ∀ J ∈ D.blocks, Biconnected R.graph J → ∀ U ∈ D.single J,
      U ∉ q.ordinary → 0.8 ≤ f U) (h : 0 < q.tr D) :
    0.8 * ((q.tr D : ℝ) + 2) ≤ (∑ U ∈ q.survive, f U) + q.E₁ := by
  have hsome : ∃ J ∈ D.blocks, 2 < (J \ q.ordinary).card := by
    by_contra! ht
    exact h.ne' (sum_eq_zero fun J hJ => Nat.sub_eq_zero_of_le (ht J hJ))
  have htree := D.shared_count q.ordinary hsome
  have htree' : ((∑ J ∈ D.blocks, (D.shared J).card : ℕ) : ℝ) +
      2*(D.small q.ordinary).card + 2 ≤ 2*(D.blocks.card : ℝ) := by exact_mod_cast htree
  have hsum := sum_le_sum (s := D.blocks) fun J hJ => q.pay_block D f nn hl hJ (hf J hJ)
  simp only [sum_add_distrib, ← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul] at hsum
  have hs : (∑ J ∈ D.blocks, if J ∈ D.small q.ordinary then (1.6 : ℝ) else 0) =
      (D.small q.ordinary).card * 1.6 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show D.small q.ordinary ⊆ D.blocks from filter_subset _ _),
      sum_const,nsmul_eq_mul]
  rw [hs] at hsum
  have hf' : (∑ J ∈ D.blocks, ∑ U ∈ D.single J, f U) ≤ ∑ U ∈ q.survive, f U := by
    rw [← sum_biUnion D.single_disjoint]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hu _ => nn _ hu)
    intro U hu
    obtain ⟨J,hJ,hU⟩ := mem_biUnion.mp hu
    exact D.single_sub hJ hU
  unfold tr
  linarith only [hsum,htree',hf',q.leaf_gap_total D hx]

/-- The terminal estimate before substituting the exposed-vertex bound. -/
theorem terminal_bound (hx : x ∈ subtourLP n) (h : 0 < q.tr D) :
    0.8 * ((q.tr D : ℝ) + 2) ≤ 2 + q.D + 6*q.E₁ + q.exposed.card + (1000/13)*q.QX q.Y := by
  have h₁ := q.paid_terminals D hx q.vertexPay (fun _ hu => q.vertex_nn hx hu)
    (fun _ hu => q.loss_le_vertex hx hu)
    (fun _ hJ hb _ hu ho => q.vertex_charge D hx hJ hb hu ho) h
  linarith only [h₁,q.vertex_total hx]

end RecursiveTSP.Price.Grid.Region.Schedule
