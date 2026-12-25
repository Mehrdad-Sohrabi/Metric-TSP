import RecursiveTSP.Competition

/-! Locate the lowest node split by the union and identify the
separating bundles used in the last three terminal cases. -/
noncomputable section
namespace RecursiveTSP.Classification.Contest
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {links : ∀ h : ↥B.family, Link x r h.val}
  {S U V P Q D : Shore n} {F G : Labels n} {e : Sym2 (Fin n)}
  (z : Contest d links P S U)

def seps (B : Bundles c x) (D S U : Shore n) : Finset ↥B.family :=
  univ.filter (fun h => h.val ⊆ interface D (S ∪ U))

theorem mem_seps {h : ↥B.family} :
    h ∈ seps B D S U ↔ h.val ⊆ interface D (S ∪ U) := by simp [seps]

theorem both_ends (h : ↥B.family) (he : e ∈ h.val) :
    ∀ i ∈ e, i ∈ (links h).A ∪ (links h).B := by
  rw [(links h).label] at he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  intro i hi
  rcases Sym2.mem_iff.mp hi with rfl|rfl
  · exact mem_union_left _ ha
  exact mem_union_right _ hb

include z in
theorem exists_split : ∃ D, Minimal d r (S ∪ U) D := by
  have hav := z.s.small.avoids.union z.t.small.avoids
  have hs := z.s.small.nonempty.mono (subset_union_left : S ⊆ S ∪ U)
  have hlo : 0.99 ≤ ∑ e ∈ cutEdges (S ∪ U), x e :=
    le_trans (by norm_num : (0.99:ℝ) ≤ 2)
      (z.a.hx.2.2 _ hs (fun h => hav.1 (h.symm ▸ mem_univ _)))
  obtain ⟨e,he⟩ := z.hits Subset.rfl hlo
  obtain ⟨hv,hm⟩ := mem_inter.mp he
  have hmark : e ∈ B.marked := (mem_union.mp hm).elim
    (fun h => (active_info h).2.1) (fun h => (active_info h).2.1)
  obtain ⟨H,hH,heH⟩ := mem_biUnion.mp hmark
  let j : ↥B.family := ⟨H,hH⟩
  obtain ⟨u,hu,v,hv',heq⟩ := mem_cutEdges_iff'.mp hv
  have htop : v ∈ top r := sub_top.mpr (links j).avoid
    ((union_subset_union (links j).left.inside (links j).right.inside)
      (both_ends (links := links) j heH v (by rw [heq];simp)))
  have ht : top r ∈ (hierarchy d r).nodes := mem_insert_self _ _
  obtain ⟨D,hD,_⟩ := minimal_below ht (S := S ∪ U)
    ⟨⟨v,mem_sdiff.mpr ⟨htop,hv'⟩⟩,⟨u,mem_inter.mpr ⟨sub_top.mpr hav hu,hu⟩⟩,
      sub_top.mp Subset.rfl⟩
  exact ⟨D,hD⟩

include z in
theorem parent_sub (hd : Minimal d r (S ∪ U) D) : P ⊆ D := by
  obtain ⟨v,hv⟩ := hd.split.first
  obtain ⟨u,hu⟩ := hd.split.second
  have hn := (mem_sdiff.mp hv).2
  rcases mem_union.mp (mem_inter.mp hu).2 with h|h
  · exact z.s.contains z.a hd.node ⟨v,mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
      fun h' => hn (mem_union_left _ h')⟩⟩ ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,h⟩⟩
  · exact z.t.contains z.a hd.node ⟨v,mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
      fun h' => hn (mem_union_right _ h')⟩⟩ ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,h⟩⟩

include z in
theorem sep_nonempty (hd : Minimal d r (S ∪ U) D) : (seps B D S U).Nonempty := by
  obtain ⟨e,he⟩ := z.hits (interface_subset D (S ∪ U))
    (le_trans (by norm_num : (0.99 : ℝ) ≤ 0.9985) (hd.mass z.a.hx z.a.h₁))
  obtain ⟨h1,h2⟩ := mem_inter.mp he
  have hm : e ∈ B.marked := (mem_union.mp h2).elim
    (fun h => (active_info h).2.1) (fun h => (active_info h).2.1)
  obtain ⟨H,hH,heH⟩ := mem_biUnion.mp hm
  let j : ↥B.family := ⟨H,hH⟩
  obtain ⟨_,hi⟩ := z.a.selected j
  refine ⟨j,mem_seps.mpr ?_⟩
  rw [(links j).label]
  exact hd.all_or_none z.a.h₀ hi ((links j).label ▸ (show e ∈ j.val from heH)) h1

include z in
theorem at_most_two (D : Shore n) : (seps B D S U).card ≤ 2 := by
  let M := seps B D S U
  have hdisj : (M : Set ↥B.family).PairwiseDisjoint (fun h => h.val) :=
    fun i _ j _ hne => B.disjoint i.property j.property (fun h => hne (Subtype.ext h))
  have hh : M.biUnion Subtype.val ⊆ cutEdges (S ∪ U) := by
    intro e he
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp he
    exact interface_subset D _ (mem_seps.mp hj hh)
  have hl : (M.card:ℝ)*0.9915 ≤ ∑ e ∈ M.biUnion Subtype.val, x e := by
    rw [sum_biUnion hdisj,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => B.mass i i.property
  have hu := hl.trans ((sum_lower z.a.hx (z.boundary hh)).trans (union_le z.a.hx _ _))
  by_contra! hn
  have ht : (3:ℝ) ≤ M.card := by exact_mod_cast (show 3 ≤ M.card from hn)
  linarith only [ht,hu,space_bound z.a z.s,space_bound z.a z.t]

theorem sides_below (h : ↥B.family) (hh : h ∈ seps B D S U) :
    (links h).A ∪ (links h).B ⊆ D := by
  have hsub := mem_seps.mp hh
  rw [(links h).label] at hsub
  obtain ⟨a,ha⟩ := (links h).marked.left
  obtain ⟨b,hb⟩ := (links h).marked.right
  refine union_subset (fun i hi => ?_) (fun i hi => ?_)
  · exact interface_ends (hsub (mem_betweenEdges_pair.mpr (.inl ⟨hi,hb⟩))) i (by simp)
  · exact interface_ends (hsub (mem_betweenEdges_pair.mpr (.inl ⟨ha,hi⟩))) i (by simp)

include z in
theorem locate (hd : Minimal d r (S ∪ U) D) (k : ↥B.family)
    (hk : (k.val ∩ active links S).Nonempty ∨ (k.val ∩ active links U).Nonempty) :
    (D ⊆ (links k).A ∨ D ⊆ (links k).B) ∨ (links k).A ∪ (links k).B ⊆ D := by
  have hP : P ⊆ (links k).A ∨ P ⊆ (links k).B := by
    rcases hk with ⟨e,he⟩ | ⟨e,he⟩
    · obtain ⟨ha,hb⟩ := mem_inter.mp he
      exact z.s.touch z.a k ha (active_info hb).1 ((active_info hb).2.2 _ ha)
    · obtain ⟨ha,hb⟩ := mem_inter.mp he
      exact z.t.touch z.a k ha (active_info hb).1 ((active_info hb).2.2 _ ha)
  obtain ⟨i,hi⟩ := z.a.selected k
  by_cases hnot : D = top r
  · rw [hnot]
    exact .inr (sub_top.mpr ((links k).avoid.mono (union_subset_union
      (links k).left.inside (links k).right.inside)))
  have hD := (mem_filter.mp ((mem_insert.mp hd.node).resolve_left hnot)).1
  obtain ⟨v,hv⟩ := z.s.split.split.nonempty
  have hvd := z.parent_sub hd hv
  have ha := z.a.nodes k
  rcases hP with h|h
  · by_cases hh : D ⊆ (links k).A
    · exact .inl (.inl hh)
    have hs := ((hierarchy d r).nested _ ha.1 _ hd.node).resolve_right
      (fun ht => ht.elim hh fun hd => disjoint_left.mp hd (h hv) hvd)
    exact .inr (union_subset hs (hi.ancestor hD ⟨hs,hh⟩))
  · by_cases hh : D ⊆ (links k).B
    · exact .inl (.inr hh)
    have hs := ((hierarchy d r).nested _ ha.2 _ hd.node).resolve_right
      (fun ht => ht.elim hh fun hd => disjoint_left.mp hd (h hv) hvd)
    exact .inr (union_subset (hi.flip.ancestor hD ⟨hs,hh⟩) hs)

include z in
theorem above (hd : Minimal d r (S ∪ U) D) (g : ↥B.family) (hg : g ∈ seps B D S U)
    (k : ↥B.family) (hn : k ∉ seps B D S U)
    (hk : (k.val ∩ active links S).Nonempty ∨ (k.val ∩ active links U).Nonempty) :
    ((links g).A ∪ (links g).B ⊆ (links k).A ∨ (links g).A ∪ (links g).B ⊆ (links k).B) ∨
    k.val ∩ (active links S ∪ active links U) ⊆ betweenEdges U S \ interface P S := by
  rcases z.locate hd k hk with big | sub
  · exact Or.inl (big.imp (fun h => (sides_below g hg).trans h)
      (fun h => (sides_below g hg).trans h))
  right
  intro e he
  obtain ⟨h1,h2⟩ := mem_inter.mp he
  have h3 : e ∉ cutEdges (S ∪ U) := by
    intro h3
    have hh := inside_interface h3 (fun i hi => sub (both_ends (links := links) k h1 i hi))
    obtain ⟨i,hi⟩ := z.a.selected k
    apply hn
    apply mem_seps.mpr
    rw [(links k).label] at h1 ⊢
    exact hd.all_or_none z.a.h₀ hi h1 hh
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · have hex : e ∈ cutEdges S ∨ e ∈ cutEdges U :=
      (mem_union.mp h2).imp (fun h => (active_info h).1) (fun h => (active_info h).1)
    induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_cutEdges_pair,mem_union,mem_betweenEdges_pair] at h3 hex ⊢
      tauto
  · rcases mem_union.mp h2 with hs|ht
    · exact (mem_sdiff.mp (z.s.active_subset z.a hs)).2
    rw [← same_interface z.part]
    exact (mem_sdiff.mp (z.t.active_subset z.a ht)).2

include z in
theorem layout : Nonempty (PeakLayout links P S U) := by
  obtain ⟨D,hd⟩ := z.exists_split
  have hc (g : ↥B.family) (hg : g ∈ seps B D S U) : g.val ⊆ cutEdges (S ∪ U) :=
    (mem_seps.mp hg).trans (interface_subset D _)
  refine ⟨⟨seps B D S U,z.sep_nonempty hd,z.at_most_two D,hc,
    fun g hg => z.touch g (hc g hg),?_,z.above hd⟩⟩
  intro g hg
  have ht := (z.touch g (hc g hg)).imp And.left And.left
  exact ⟨touches_live z.s g ht,touches_live z.t g ht⟩

end RecursiveTSP.Classification.Contest
