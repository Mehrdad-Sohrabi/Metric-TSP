import RecursiveTSP.TerminalGeometry

/-! The exceptional-label budget and the one-terminal estimate. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {S P Q A : Shore n} {e : Sym2 (Fin n)} {F G : Labels n}

theorem Terminal.bad_witness (s : Terminal d r links S P) (a : Actual d links)
    (he : e ∈ unusual links S) :
    ∃ X ∈ (hierarchy d r).nodes, P ⊆ X ∧ ¬ S ⊆ X ∧ ∃ u ∈ e, u ∈ X := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp he
  have hh := (mem_filter.mp ha).1
  have hn' : ¬ ∀ h, e ∈ h.val → S ⊆ (links h).A ∨ S ⊆ (links h).B :=
    fun h => hn (mem_filter.mpr ⟨ha,h⟩)
  push Not at hn'
  obtain ⟨h,hj,h1,h2⟩ := hn'
  have hp := s.touch a h hj hh ((active_info ha).2.2 h hj)
  rw [(links h).label] at hj
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hj).2
  rcases hp with hp | hp
  · exact ⟨_,(a.nodes h).1,hp,h1,u,by simp,hu⟩
  exact ⟨_,(a.nodes h).2,hp,h2,v,by simp,hv⟩

theorem Terminal.cover (s : Terminal d r links S P) (a : Actual d links)
    (hne : (unusual links S).Nonempty) :
    ∃ X ∈ (hierarchy d r).nodes, P ⊆ X ∧ ¬ S ⊆ X ∧
      ∀ e ∈ unusual links S, ∃ u ∈ e, u ∈ X := by
  let C := (hierarchy d r).nodes.filter fun X => P ⊆ X ∧ ¬ S ⊆ X
  obtain ⟨e,he⟩ := hne
  obtain ⟨X,hX,h1,h2,_⟩ := s.bad_witness a he
  obtain ⟨Y,hY,hm⟩ := exists_max_image C card ⟨X,mem_filter.mpr ⟨hX,h1,h2⟩⟩
  obtain ⟨hy,h3,h4⟩ := mem_filter.mp hY
  refine ⟨Y,hy,h3,h4,fun f hf => ?_⟩
  obtain ⟨Z,hZ,h5,h6,u,hu,h7⟩ := s.bad_witness a hf
  refine ⟨u,hu,?_⟩
  rcases (hierarchy d r).nested _ hZ _ hy with hz | hz | hz
  · exact hz h7
  · exact (eq_of_subset_of_card_le hz (hm Z (mem_filter.mpr ⟨hZ,h5,h6⟩))).symm ▸ h7
  obtain ⟨v,hv⟩ := s.split.split.nonempty
  exact (disjoint_left.mp hz (h5 hv) (h3 hv)).elim

theorem interface_ends (he : e ∈ interface P S) : ∀ u ∈ e, u ∈ P := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  intro u hu
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact (mem_sdiff.mp ha).1
  exact (mem_inter.mp hb).1

theorem sum_lower (hx : x ∈ subtourLP n) (h : F ⊆ G) :
    (∑ e ∈ F, x e) ≤ ∑ e ∈ G, x e :=
  sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hx.1 e)

theorem Terminal.bad_bound (s : Terminal d r links S P) (a : Actual d links) :
    (∑ e ∈ unusual links S, x e) ≤ 0.003 + 0.00025 := by
  rcases (unusual links S).eq_empty_or_nonempty with he | he
  · rw [he,sum_empty]; norm_num
  obtain ⟨X,hX,hP,hs,hall⟩ := s.cover a he
  have hb := node_bounds a.hx a.h₁ hX
  have hnn : (Xᶜ ∩ S).Nonempty := by
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hs
    exact ⟨i,mem_inter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hi).2,(mem_sdiff.mp hi).1⟩⟩
  have hnn' : (Xᶜ \ S).Nonempty :=
    ⟨r.u₀,mem_sdiff.mpr ⟨mem_compl.mpr hb.1.1,s.small.avoids.1⟩⟩
  have hm : 0.9985 ≤ ∑ e ∈ interface Xᶜ S, x e := by
    have hj := bundle_identity x (show Disjoint (Xᶜ \ S) (Xᶜ ∩ S) from
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)
    rw [sdiff_union_inter,cutSum_compl] at hj
    obtain ⟨u,hu⟩ := s.split.split.nonempty
    have ho (D : Shore n) (hd : D ⊆ Xᶜ) : D ≠ univ :=
      fun h => mem_compl.mp (hd (h.symm ▸ mem_univ u)) (hP hu)
    unfold interface
    linarith only [hj,hb.2,a.hx.2.2 _ hnn (ho _ inter_subset_left),
      a.hx.2.2 _ hnn' (ho _ sdiff_subset)]
  have hsep : Disjoint (unusual links S) (interface P S) :=
    disjoint_left.mpr fun _ hu => (mem_sdiff.mp (s.active_subset a (mem_sdiff.mp hu).1)).2
  have hout : Disjoint (unusual links S ∪ interface P S) (interface Xᶜ S) := by
    refine disjoint_left.mpr fun e he h' => ?_
    rcases mem_union.mp he with he | he
    · obtain ⟨i,hi,hx⟩ := hall e he
      exact (mem_compl.mp (interface_ends h' i hi)) hx
    obtain ⟨i,hi⟩ := exists_mem_sym2 e
    exact (mem_compl.mp (interface_ends h' i hi)) (hP (interface_ends he i hi))
  have sub : (unusual links S ∪ interface P S) ∪ interface Xᶜ S ⊆ cutEdges S :=
    union_subset (union_subset (fun _ he => (active_info (mem_sdiff.mp he).1).1)
      (interface_subset P S)) (interface_subset Xᶜ S)
  have htot := sum_lower a.hx sub
  rw [sum_union hout,sum_union hsep, ← cutSum] at htot
  linarith only [hm,htot,s.split.mass a.hx a.h₁,s.small.mass]

theorem Terminal.mass (s : Terminal d r links S P) (a : Actual d links) :
    (∑ e ∈ active links S, x e) ≤ 1.00175 := by
  have hh := sum_lower a.hx (s.active_subset a)
  have h := sum_sdiff (f := x) (interface_subset P S)
  rw [← cutSum] at h
  linarith only [hh,h,s.small.mass,s.split.mass a.hx a.h₁]

theorem Terminal.mean (s : Terminal d r links S P) (a : Actual d links)
    (laws : ∀ h, BoundaryLaw μ (links h).data) :
    μ.expect (charge links laws a.hx S (cutEdges S)) ≤
      beta*0.115*(0.63 * (∑ e ∈ active links S, x e) + 0.00325) := by
  have h := mixed_mean links laws a.hx s.small.nonempty (by linarith [s.small.mass])
    (regular_good links S) (s.bad_bound a) (disjoint_sdiff_self_right)
  rw [regular_union] at h
  refine (avg_mono μ (fun T ht => (s.full_charge laws a.hx ht).le)).trans (h.trans ?_)
  have hs := sum_lower a.hx (show regular links S ⊆ active links S from filter_subset _ _)
  exact mul_le_mul_of_nonneg_left (by linarith only [hs])
    (mul_nonneg beta_pos.le (by norm_num))

end RecursiveTSP.Classification
