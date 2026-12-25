import RecursiveTSP.CleanSplit

/-! The even tail after removing the unique successful bundle label. -/
noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Retention Exterior Classical

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {G : Labels n}
  {μ : TreeDist n (r.restrict x)} (g : Link x r G) (K : BoundaryLaw μ g.data)
  (hx : x ∈ subtourLP n) {S S' U W : Shore n} {T : Labels n}

theorem side_subset (hu : U = g.U ∨ U = g.V) : U ⊆ g.U ∪ g.V := by
  rcases hu with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

include hx in
theorem split_budget (hu : U = g.U ∨ U = g.V) (hs : S ⊆ U) :
    (∑ e ∈ betweenEdges S (U \ S), x e) +
      (∑ e ∈ betweenEdges S (g.U ∪ g.V)ᶜ, x e) + (∑ e ∈ G ∩ cutEdges S, x e) ≤
      cutSum x S := by
  have hsub := g.side_subset hu
  have hsub' := hs.trans hsub
  have hn : ∀ e ∈ betweenEdges S (U \ S), e ∉ G := by
    intro e he hg
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    have hb' := (mem_sdiff.mp hb).1
    rcases hu with rfl | rfl
    · exact (mem_betweenEdges_pair.mp (g.extremal_bundle hg)).elim
        (fun h => disjoint_left.mp g.sep hb' h.2)
        (fun h => disjoint_left.mp g.sep (hs ha) h.2)
    · exact (mem_betweenEdges_pair.mp (g.extremal_bundle hg)).elim
        (fun h => disjoint_left.mp g.sep h.1 (hs ha))
        (fun h => disjoint_left.mp g.sep h.1 hb')
  have hd : Disjoint (betweenEdges S (U \ S)) (betweenEdges S (g.U ∪ g.V)ᶜ) := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    exact (mem_betweenEdges_pair.mp he').elim
      (fun h => mem_compl.mp h.2 (hsub (mem_sdiff.mp hb).1))
      (fun h => mem_compl.mp h.2 (hsub' ha))
  have hd' : Disjoint (betweenEdges S (U \ S) ∪ betweenEdges S (g.U ∪ g.V)ᶜ)
      (G ∩ cutEdges S) := by
    refine disjoint_left.mpr fun e he he' => ?_
    have hg := g.extremal_bundle (mem_inter.mp he').1
    rcases mem_union.mp he with h | h
    · exact hn _ h (mem_inter.mp he').1
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp h).2
    exact mem_compl.mp hb ((mem_betweenEdges_pair.mp hg).elim (fun h => mem_union.mpr (.inr h.2))
      (fun h => mem_union.mpr (.inl h.1)))
  rw [← sum_union hd,← sum_union hd',cutSum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hx.1 _)
  intro e he
  rcases mem_union.mp he with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp h).2
      exact mem_cutEdges_pair.mpr (.inl ⟨ha,(mem_sdiff.mp hb).2⟩)
    · obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp h).2
      exact mem_cutEdges_pair.mpr (.inl ⟨ha,fun h => mem_compl.mp hb (hsub' h)⟩)
  exact (mem_inter.mp h).2

theorem even_crossing (hu : U = g.U ∨ U = g.V) (hs : S ⊂ U) (hn : S.Nonempty)
    (ht : μ.prob T ≠ 0) (hc : g.cleanChance K hx T ≠ 0)
    (he : T ∩ betweenEdges S (g.U ∪ g.V)ᶜ = ∅)
    (hy : Even (T ∩ (cutEdges S \ G)).card) : 2 ≤ (betweenEdges S (U \ S) ∩ T).card := by
  rw [g.clean_inner K hx hu hs.1 ht hc he] at hy
  have hu' : full U T := by
    have h := (g.cleanChance_ne K hx hc).1
    exact hu.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2.1)
  have hdis : Disjoint S (U \ S) := disjoint_sdiff_self_right
  have hcnt := card_internal_union_inter hdis T
  have hcard := card_union_of_disjoint hdis
  rw [union_sdiff_of_subset hs.1] at hcnt hcard
  have ha := card_internal_inter_add_one_le (μ.support_spanningTree _ ht) hn
  have hb := card_internal_inter_add_one_le (μ.support_spanningTree _ ht) (sdiff_nonempty.mpr hs.2)
  unfold full at hu'
  rw [Nat.even_iff] at hy
  omega

theorem even_tail (hu : g.Oriented W U) (hs : S ⊆ W) (hh : S ⊂ U) (hn : S.Nonempty) :
    μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then g.cleanChance K hx T else 0) ≤
    0.115 * ((∑ e ∈ betweenEdges S (U \ S), x e) - 1 + (cutSum x U - 2)/2 +
      if W = U then 1.23 * (∑ e ∈ betweenEdges S (g.U ∪ g.V)ᶜ, x e) else 0) := by
  let I := betweenEdges S (U \ S)
  let E := betweenEdges S (g.U ∪ g.V)ᶜ
  let p := K.plan hx
  have hi := p.accepted_crossing_tail hx K.entropy K.inside hn (sdiff_nonempty.mpr hh.2)
    disjoint_sdiff_self_right (by rw [union_sdiff_of_subset hh.1]; exact g.side_subset hu.side)
  rw [union_sdiff_of_subset hh.1] at hi
  let out (T : Labels n) : ℝ := if W = U then ((T ∩ E).card : ℝ) * p.chance hx T else 0
  have ho : μ.expect out ≤ 0.115 *
      (if W = U then 1.23 * (∑ e ∈ E, x e) else 0) := by
    by_cases hw : W = U
    · have hb : K.hitMean hx E ≤ 1.23 * ∑ e ∈ E, x e := by
        rcases hu.side with rfl | rfl
        · apply K.hit_bound hx (.inl rfl : Geometry.side g.U g.V = _ ∨ _)
          intro e he
          obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
          exact mem_betweenEdges_pair.mpr (.inl ⟨hh.1 ha,hb⟩)
        · apply K.hit_bound hx (.inr rfl : Geometry.side g.V g.U = _ ∨ _)
          intro e he
          obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
          rw [Geometry.side,union_comm]
          exact mem_betweenEdges_pair.mpr (.inl ⟨hh.1 ha,hb⟩)
      simp only [out,ite_eq_left hw]
      rw [mul_comm]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.115)).mp hb
    simp [out,hw,μ.expect_const]
  have htot : μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then
        g.cleanChance K hx T else 0) ≤
      μ.expect (fun T => (if 2 ≤ (I ∩ T).card then p.chance hx T else 0) + out T) := by
    refine avg_mono μ fun T ht => ?_
    have hn' := (p.chance_bounds hx T).1
    have h1 : 0 ≤ out T := ite_nonneg (mul_nonneg (Nat.cast_nonneg _) hn') le_rfl
    have h2 : 0 ≤ (if 2 ≤ (I ∩ T).card then p.chance hx T else 0) := ite_nonneg hn' le_rfl
    by_cases hc : g.cleanChance K hx T = 0
    · rw [hc,ite_self]; exact add_nonneg h2 h1
    split
    · rename_i hy
      apply (g.cleanChance_bounds K hx T).2.trans
      by_cases he : T ∩ E = ∅
      · have h : 2 ≤ (I ∩ T).card := g.even_crossing K hx hu.side hh hn ht hc he hy
        rw [ite_eq_left h]
        exact le_add_of_nonneg_right h1
      · have hw : W = U := by_contra fun h => he (g.clean_excluded K hx hu h hs hc)
        have hcard : 1 ≤ ((T ∩ E).card : ℝ) := by
          exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
        refine le_add_of_nonneg_of_le h2 ?_
        simp only [out,ite_eq_left hw]
        exact le_mul_of_one_le_left hn' hcard
    · exact add_nonneg h2 h1
  rw [μ.expect_add] at htot
  exact htot.trans ((add_le_add hi ho).trans_eq (mul_add _ _ _).symm)

end RecursiveTSP.Link
