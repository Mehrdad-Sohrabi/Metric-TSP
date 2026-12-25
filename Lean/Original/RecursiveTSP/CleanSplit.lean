import RecursiveTSP.CleanChance

/-!
# The side count on clean outcomes

The only tree edge between the two extremal shores belongs to the
marked bundle. Removing it leaves the internal split of a test set,
plus the accepted exterior labels. When a child is strictly smaller
than its extremal shore those exterior labels are excluded.
-/

noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Retention Exterior Classical

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {G : Labels n}
  {μ : TreeDist n (r.restrict x)} (g : Link x r G) (K : BoundaryLaw μ g.data)
  (hx : x ∈ subtourLP n) {S S' U W : Shore n} {T : Labels n}

theorem odd_joined (hd : Disjoint S S') (h : Odd (T ∩ cutEdges S').card)
    (h' : ¬Odd (T ∩ cutEdges S).card) : Odd (T ∩ cutEdges (S ∪ S')).card := by
  let y (e : Sym2 (Fin n)) : ℝ := if e ∈ T then 1 else 0
  have hy (L : Labels n) : (∑ e ∈ L, y e) = ((T ∩ L).card : ℝ) := by
    rw [inter_comm]
    simp only [y, ← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
  have he := cutSum_add_cutSum_of_disjoint y hd
  rw [← sum_betweenEdges _ hd,cutSum,cutSum,cutSum,hy,hy,hy,hy] at he
  have hh : (T ∩ cutEdges S).card + (T ∩ cutEdges S').card =
      2 * (T ∩ betweenEdges S S').card + (T ∩ cutEdges (S ∪ S')).card := by
    exact_mod_cast he
  rw [Nat.odd_iff] at h h' ⊢
  omega

/-- The child W together with the corresponding extremal shore U. -/
structure Oriented (W U : Shore n) : Prop where
  side : U = g.U ∨ U = g.V
  sub : W ⊆ U
  cut : cutSum x W ≤ 2.003
  small : W ≠ U → cutSum x U ≤ 2.00025
  crosses : G ⊆ cutEdges W
  blocked : W ≠ U → betweenEdges W (g.U ∪ g.V)ᶜ ⊆ Geometry.exclusions x g.A g.B g.U g.V

theorem oriented (he : W = g.A ∨ W = g.B) : ∃ U, g.Oriented W U := by
  rcases he with rfl | rfl
  · refine ⟨g.U,.inl rfl,g.left.inside,g.marked.bound₁,
      fun h => g.left.same_or_small.resolve_left (Ne.symm h),?_,?_⟩
    · intro e he
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (g.label ▸ he : e ∈ betweenEdges g.A g.B)).2
      exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp g.marked.sep.symm hv⟩)
    · intro h e he
      exact mem_union.mpr (.inl (Geometry.mem_banned.mpr
        ⟨_,⟨g.marked.left,Finset.ssubset_iff_subset_ne.mpr ⟨g.left.inside,h⟩,.inl rfl⟩,he⟩))
  · refine ⟨g.V,.inr rfl,g.right.inside,g.marked.bound₂,
      fun h => g.right.same_or_small.resolve_left (Ne.symm h),?_,?_⟩
    · intro e he
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (g.label ▸ he : e ∈ betweenEdges g.A g.B)).2
      exact mem_cutEdges_pair.mpr (.inr ⟨hv,disjoint_left.mp g.marked.sep hu⟩)
    · intro h e he
      rw [union_comm] at he
      exact mem_union.mpr (.inr (Geometry.mem_banned.mpr
        ⟨_,⟨g.marked.right,Finset.ssubset_iff_subset_ne.mpr ⟨g.right.inside,h⟩,.inl rfl⟩,he⟩))

theorem extremal_bundle : G ⊆ betweenEdges g.U g.V := by
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (g.label ▸ he : e ∈ betweenEdges g.A g.B)).2
  exact mem_betweenEdges_pair.mpr (.inl ⟨g.left.inside hu,g.right.inside hv⟩)

theorem clean_core (ht : μ.prob T ≠ 0) (hc : g.cleanChance K hx T ≠ 0) :
    betweenEdges g.U g.V ∩ T = G ∩ T := by
  obtain ⟨hclean,ha⟩ := g.cleanChance_ne K hx hc
  obtain ⟨i,j,hij⟩ := (K.plan hx).supported hx ha
  have ht' := μ.support_spanningTree _ ht
  have hw := (inducesTreeOn_iff_card ht' (g.U ∪ g.V)).mp ⟨ht',hij.1⟩
  have h := card_between_eq_one_of_counts g.sep hclean.1 hclean.2.1 hw
  exact (eq_of_subset_of_card_le (inter_subset_inter_right g.extremal_bundle)
    (h.trans (g.success_one (g.clean_success K hx ht hc)).symm).le).symm

theorem clean_excluded (hu : g.Oriented W U) (hw : W ≠ U) (hs : S ⊆ W)
    (hc : g.cleanChance K hx T ≠ 0) : T ∩ betweenEdges S (g.U ∪ g.V)ᶜ = ∅ := by
  obtain ⟨i,j,hij⟩ := (K.plan hx).supported hx (g.cleanChance_ne K hx hc).2
  have hp : T ∩ cutEdges (g.U ∪ g.V) = {i.val,j.val} := hij.2
  refine eq_empty_of_forall_notMem fun e h => ?_
  obtain ⟨ht,he⟩ := mem_inter.mp h
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  have hd := hu.blocked hw (mem_betweenEdges_pair.mpr (.inl ⟨hs ha,hb⟩))
  have hm : s(a,b) ∈ ({i.val,j.val} : Labels n) := hp ▸ mem_inter.mpr ⟨ht,g.data.subset hd⟩
  rw [mem_insert,mem_singleton] at hm
  exact hm.elim (fun h => (mem_sdiff.mp i.property).2 (h ▸ hd))
    (fun h => (mem_sdiff.mp j.property).2 (h ▸ hd))

theorem clean_inner (hu : U = g.U ∨ U = g.V) (hs : S ⊆ U)
    (ht : μ.prob T ≠ 0) (hc : g.cleanChance K hx T ≠ 0)
    (he : T ∩ betweenEdges S (g.U ∪ g.V)ᶜ = ∅) :
    T ∩ (cutEdges S \ G) = betweenEdges S (U \ S) ∩ T := by
  ext e
  constructor
  · intro h
    obtain ⟨hT,h'⟩ := mem_inter.mp h
    obtain ⟨hs',hg⟩ := mem_sdiff.mp h'
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_cutEdges_iff''.mp hs'
    have hin : b ∈ g.U ∪ g.V := by
      by_contra hh
      have hmem : s(a,b) ∈ T ∩ betweenEdges S (g.U ∪ g.V)ᶜ :=
        mem_inter.mpr ⟨hT,mem_betweenEdges_pair.mpr (.inl ⟨ha,mem_compl.mpr hh⟩)⟩
      exact notMem_empty _ (he ▸ hmem)
    refine mem_inter.mpr ⟨mem_betweenEdges_pair.mpr
      (.inl ⟨ha,mem_sdiff.mpr ⟨?_,mem_compl.mp hb⟩⟩),hT⟩
    by_contra hn
    apply hg
    have hm : s(a,b) ∈ betweenEdges g.U g.V := by
      rcases hu with rfl | rfl
      · exact mem_betweenEdges_pair.mpr (.inl ⟨hs ha,(mem_union.mp hin).resolve_left hn⟩)
      · exact mem_betweenEdges_pair.mpr (.inr ⟨(mem_union.mp hin).resolve_right hn,hs ha⟩)
    exact (mem_inter.mp (g.clean_core K hx ht hc ▸ mem_inter.mpr ⟨hm,hT⟩ :
      s(a,b) ∈ G ∩ T)).1
  · intro h
    obtain ⟨he,ht⟩ := mem_inter.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
    refine mem_inter.mpr ⟨ht,mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr (.inl ⟨ha,hn⟩),?_⟩⟩
    intro h'
    have hm := mem_betweenEdges_pair.mp (g.extremal_bundle h')
    rcases hu with rfl | rfl
    · exact hm.elim (fun h => disjoint_left.mp g.sep hb h.2)
        (fun h => disjoint_left.mp g.sep (hs ha) h.2)
    · exact hm.elim (fun h => disjoint_left.mp g.sep h.1 (hs ha))
        (fun h => disjoint_left.mp g.sep h.1 hb)

end RecursiveTSP.Link
