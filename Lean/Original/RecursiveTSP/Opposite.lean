import RecursiveTSP.Exceptional

/-! A common interface and the two terminal orientations it can support. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {S U V P Q A : Shore n} {e : Sym2 (Fin n)} {F G R : Labels n}

theorem Minimal.parent_eq (s : Minimal d r S P) (t : Minimal d r U Q)
    (he : e ∈ interface P S) (he' : e ∈ interface Q U) : P = Q := by
  have split (X Y Z : Shore n) (h : e ∈ interface X Z) (h' : ∀ i ∈ e, i ∈ Y)
      (ha : AvoidsRootEdge r Y) : SplitWitness r Z Y := by
    obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp h).2
    exact ⟨⟨i,mem_sdiff.mpr ⟨h' _ (by simp),(mem_sdiff.mp hi).2⟩⟩,
      ⟨j,mem_inter.mpr ⟨h' _ (by simp),(mem_inter.mp hj).2⟩⟩,ha⟩
  by_contra hn
  rcases (hierarchy d r).nested _ s.node _ t.node with h|h|h
  · exact t.minimal _ s.node (Finset.ssubset_iff_subset_ne.mpr ⟨h,hn⟩)
      (split Q P U he' (interface_ends he) s.split.avoid)
  · exact s.minimal _ t.node (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hn⟩)
      (split P Q S he (interface_ends he') t.split.avoid)
  obtain ⟨i,hi⟩ := exists_mem_sym2 e
  exact disjoint_left.mp h (interface_ends he i hi) (interface_ends he' i hi)

theorem flip (he : P ∩ U = P \ S) : P ∩ S = P \ U := by
  ext v
  have hh := Finset.ext_iff.mp he v
  simp only [mem_inter,mem_sdiff] at hh ⊢
  tauto

theorem same_interface (he : P ∩ U = P \ S) : interface P U = interface P S := by
  unfold interface
  rw [he,← flip he,LaminarTree.between_swap]

theorem part_between (he : P ∩ U = P \ S) :
    interface P S ⊆ betweenEdges U S := by
  intro f hf
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hf).2
  rw [← he] at hu
  exact mem_betweenEdges_pair.mpr (.inl ⟨(mem_inter.mp hu).2,(mem_inter.mp hv).2⟩)

theorem no_overlap (hs : Small x r S) (ht : Small x r U) (hx : x ∈ subtourLP n)
    (h : 0.001 < pairSum x (U \ S) (S \ U)) : Disjoint U S := by
  by_contra hd
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  have h1 := hx.2.2 (U ∩ S) ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩
    (fun hh => hs.avoids.1 (mem_inter.mp (hh.symm ▸ mem_univ _ : r.u₀ ∈ U ∩ S)).2)
  have h2 := hx.2.2 (U ∪ S) (ht.nonempty.mono subset_union_left)
    (fun hh => (ht.avoids.union hs.avoids).1 (hh.symm ▸ mem_univ _))
  linarith only [h1,h2,h,hs.mass,ht.mass,cutSum_submodular_identity x U S]

theorem opposite_disjoint (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (he : P ∩ U = P \ S) : Disjoint U S := by
  refine no_overlap s.small t.small a.hx ?_
  have h := s.split.mass a.hx a.h₁
  have hd : Disjoint (P \ S) (P ∩ S) := disjoint_left.mpr fun _ h1 h2 =>
    (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
  rw [interface,sum_betweenEdges x hd] at h
  refine lt_of_lt_of_le (by norm_num : (0.001:ℝ) < 0.9985) (h.trans (mass_mono a.hx ?_ ?_))
  · exact fun _ hu => mem_sdiff.mpr ⟨(mem_inter.mp (he.symm ▸ hu)).2,(mem_sdiff.mp hu).2⟩
  · exact fun _ hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).2,(mem_sdiff.mp (flip he ▸ hu)).2⟩

theorem small_pair_mass (s : Small x r S) (t : Small x r U) (hx : x ∈ subtourLP n)
    (hd : Disjoint S U) : pairSum x S U ≤ 1.00025 := by
  have hl := hx.2.2 (S ∪ U) (s.nonempty.mono subset_union_left)
    (fun h => (s.avoids.union t.avoids).1 (h.symm ▸ mem_univ _))
  linarith only [hl,s.mass,t.mass,cutSum_add_cutSum_of_disjoint x hd]

private theorem retained_whole (hp : AvoidsRootEdge r P)
    (hR : IsSpanningTree n R) (hU : keep P U R) (he : e ∈ interface P U ∩ R)
    (hv : V ⊆ P) (hfull : full V R) (hm : ¬ ∀ i ∈ e, i ∈ V) :
    V ⊆ U ∨ Disjoint V U := by
  by_cases hvu : V ⊆ U
  · exact .inl hvu
  right
  by_contra hd
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  have h : SplitWitness r U V := ⟨sdiff_nonempty.mpr hvu,⟨i,mem_inter.mpr ⟨hi,hj⟩⟩,hp.mono hv⟩
  obtain ⟨f,hf⟩ := card_pos.mp (h.cross hR hfull)
  obtain ⟨hf,hfR⟩ := mem_inter.mp hf
  have hf' : f ∈ interface P U := by
    obtain ⟨u,hu,v,hw,rfl⟩ := (mem_filter.mp hf).2
    exact mem_betweenEdges_pair.mpr (.inl
      ⟨mem_sdiff.mpr ⟨hv (mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2⟩,
       mem_inter.mpr ⟨hv (mem_inter.mp hw).1,(mem_inter.mp hw).2⟩⟩)
  have heq : e = f := card_le_one.mp (unique_edge hU).le _ he _ (mem_inter.mpr ⟨hf',hfR⟩)
  exact hm (heq.symm ▸ interface_ends hf)

theorem retained_partition (_s : Minimal d r S P) (t : Minimal d r U P) (hR : IsSpanningTree n R)
    (hs : keep P S R) (ht : keep P U R) (he : e ∈ interface P S ∩ R)
    (he' : e ∈ interface P U ∩ R) : P ∩ U = P ∩ S ∨ P ∩ U = P \ S := by
  obtain ⟨u,hu,v,hv,hf⟩ := (mem_filter.mp (mem_inter.mp he).1).2
  have h1 := retained_whole t.split.avoid hR ht he' sdiff_subset hs.2.1
    (fun h => (mem_sdiff.mp (h v (by rw [hf]; simp))).2 (mem_inter.mp hv).2)
  have h2 := retained_whole t.split.avoid hR ht he' inter_subset_left hs.2.2
    (fun h => (mem_sdiff.mp hu).2 (mem_inter.mp (h u (by rw [hf]; simp))).2)
  have h3 := (mem_inter.mp he').1
  rw [hf] at h3
  rcases mem_betweenEdges_pair.mp h3 with ⟨hu',hv'⟩ | ⟨hv',hu'⟩
  · have hy := h2.resolve_right fun h => disjoint_left.mp h hv (mem_inter.mp hv').2
    have hn := h1.resolve_left fun h => (mem_sdiff.mp hu').2 (h hu)
    refine .inl (Subset.antisymm (fun i hi => ?_) (subset_inter inter_subset_left hy))
    exact mem_inter.mpr ⟨(mem_inter.mp hi).1,by_contra fun h =>
      disjoint_left.mp hn (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,h⟩) (mem_inter.mp hi).2⟩
  · have hy := h1.resolve_right fun h => disjoint_left.mp h hu (mem_inter.mp hu').2
    have hn := h2.resolve_left fun h => (mem_sdiff.mp hv').2 (h hv)
    refine .inr (Subset.antisymm (fun i hi => ?_) (subset_inter sdiff_subset hy))
    exact mem_sdiff.mpr ⟨(mem_inter.mp hi).1,fun h => disjoint_left.mp hn
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,h⟩) (mem_inter.mp hi).2⟩

end RecursiveTSP.Classification
