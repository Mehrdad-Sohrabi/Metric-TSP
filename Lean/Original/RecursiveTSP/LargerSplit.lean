import RecursiveTSP.TerminalGeometry
import RecursiveTSP.ReferenceNesting

/-!
# The part of a larger witness crossing a minimal node

Choose the smallest node at which the larger witness meets both sides.
If a marked label is present, its two children give a replacement set
and the shore lies inside one extremal side of that bundle.
-/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Price Geometry Retention Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {links : ∀ h : ↥B.family, Link x r h.val}
  {S Q K A C U : Shore n}

private theorem other_interface (hx : x ∈ subtourLP n) (hp : K ≠ univ)
    (ha : (K \ S).Nonempty) (hb : (K ∩ S).Nonempty)
    (hk : cutSum x K ≤ 2.003) : 0.9985 ≤ ∑ e ∈ interface K S, x e := by
  have hd : Disjoint (K \ S) (K ∩ S) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (mem_inter.mp hv).2
  have h := cutSum_add_cutSum_of_disjoint x hd
  rw [sdiff_union_inter] at h
  have h₁ := hx.2.2 _ ha (fun he => hp (eq_univ_of_subset_of_eq_univ sdiff_subset he))
  have h₂ := hx.2.2 _ hb (fun he => hp (eq_univ_of_subset_of_eq_univ inter_subset_left he))
  rw [interface,sum_betweenEdges _ hd]
  linarith only [h,h₁,h₂,hk]

private theorem inside_side (hx : x ∈ subtourLP n) (hs : Small x r S)
    (h : Marked x r.u₀ A C) (hu : Extremal x r.u₀ A C U)
    (ha : (S ∩ A).Nonempty) (hc : Disjoint S C)
    {F : Labels n} (hf : F ⊆ betweenEdges A C) (hfs : F ⊆ cutEdges S)
    (hm : 0.991375 ≤ ∑ e ∈ F, x e) : S ⊆ U := by
  by_cases hi : A ⊆ S
  · exact hu.largest _ ⟨hi,hc,hs.avoids.1,hs.mass⟩
  suffices hh : S ⊆ A from hh.trans hu.inside
  by_contra hn
  obtain ⟨b,hb⟩ := h.right
  obtain ⟨a,ha'⟩ := h.left
  have h₁ := other_interface hx (show A ≠ univ from fun he => h.root₁ (he.symm ▸ mem_univ _))
    (sdiff_nonempty.mpr hi) (by rw [inter_comm]; exact ha) h.bound₁
  have h₂ := other_interface (K := Aᶜ) hx
    (fun he => mem_compl.mp (show a ∈ Aᶜ by rw [he]; simp) ha')
    (show (Aᶜ \ S).Nonempty from ⟨b,mem_sdiff.mpr
      ⟨mem_compl.mpr (disjoint_left.mp h.sep.symm hb),disjoint_left.mp hc.symm hb⟩⟩)
    (by rw [inter_comm]; simpa [sdiff_eq_inter_compl] using sdiff_nonempty.mpr hn)
    (by rw [cutSum_compl]; exact h.bound₁)
  have hd : Disjoint (interface A S) (interface Aᶜ S) :=
    disjoint_interfaces (disjoint_compl_right.mono sdiff_subset sdiff_subset)
  have hd' : Disjoint F (interface A S ∪ interface Aᶜ S) := by
    refine disjoint_left.mpr fun e he ht => ?_
    obtain ⟨u,hu',v,hv,rfl⟩ := (mem_filter.mp (hf he)).2
    rcases mem_union.mp ht with ht | ht
    · exact disjoint_left.mp h.sep (mem_internalEdges_pair.mp
        (interface_internal A S ht)).2.2 hv
    exact mem_compl.mp (mem_internalEdges_pair.mp (interface_internal Aᶜ S ht)).2.1 hu'
  have hle := sum_le_sum_of_subset_of_nonneg (union_subset hfs
    (union_subset (interface_subset A S) (interface_subset Aᶜ S))) (fun e _ _ => hx.1 e)
  rw [sum_union hd',sum_union hd,← cutSum] at hle
  linarith only [h₁,h₂,hm,hle,hs.mass]

theorem larger_mass (hx : x ∈ subtourLP n) (hq : Small x r Q) (ha : AvoidsRootEdge r K)
    (hk : cutSum x K ≤ 2.017) (hw : SplitWitness r S (Q ∩ K)) :
    0.991375 ≤ ∑ e ∈ interface (Q ∩ K) S, x e := by
  linarith only [hw.interface_mass hx,inter_excess hx hq.avoids ha hq.nonempty,hq.mass,hk]

private theorem subchild (hK : K ∈ (hierarchy d r).nodes)
    (ha : A ∈ (hierarchy d r).nodes) (hd : Disjoint A C)
    {u v : Fin n} (hu : u ∈ A) (hv : v ∈ C) (hu' : u ∈ K) (hv' : v ∈ K) :
    A ⊂ K := by
  have hnot : ¬K ⊆ A := fun h => disjoint_left.mp hd (h hv') hv
  exact ⟨((hierarchy d r).nested _ ha _ hK).resolve_right fun h =>
    h.elim hnot (fun h => disjoint_left.mp h hu hu'),hnot⟩

private theorem split_orientation (a : Actual d links) (hs : Small x r S)
    (hq : Small x r Q) (hlt : S ⊂ Q)
    (hK : K ∈ (hierarchy d r).nodes)
    (hmin : ∀ W ∈ (hierarchy d r).nodes, W ⊂ K → ¬SplitWitness r S (Q ∩ W))
    (ha : A ∈ (hierarchy d r).nodes) (hc : C ∈ (hierarchy d r).nodes)
    (h : Marked x r.u₀ A C) (hu : Extremal x r.u₀ A C U)
    {u v : Fin n} (hua : u ∈ A) (hvc : v ∈ C)
    (hu' : u ∈ (Q ∩ K) ∩ S) (hv' : v ∈ (Q ∩ K) \ S) :
    AvoidsRootEdge r (A ∪ C) ∧ SplitWitness r S (Q ∩ (A ∪ C)) ∧
      interface (Q ∩ (A ∪ C)) S ⊆ betweenEdges A C ∧ S ⊆ U := by
  obtain ⟨huk,hus⟩ := mem_inter.mp hu'
  obtain ⟨hvk,hvs⟩ := mem_sdiff.mp hv'
  have huq := (mem_inter.mp huk).1
  have hvq := (mem_inter.mp hvk).1
  have hA := subchild hK ha h.sep hua hvc (mem_inter.mp huk).2 (mem_inter.mp hvk).2
  have hC := subchild hK hc h.sep.symm hvc hua (mem_inter.mp hvk).2 (mem_inter.mp huk).2
  have hi : Q ∩ A ⊆ S := by
    intro b hb
    exact by_contra fun hh => hmin _ ha hA
      ⟨⟨b,mem_sdiff.mpr ⟨hb,hh⟩⟩,⟨u,mem_inter.mpr ⟨mem_inter.mpr ⟨huq,hua⟩,hus⟩⟩,
        hq.avoids.mono inter_subset_left⟩
  have hd : Disjoint S C := by
    refine disjoint_left.mpr fun b hb hb' => hmin _ hc hC
      ⟨⟨v,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvq,hvc⟩,hvs⟩⟩,
        ⟨b,mem_inter.mpr ⟨mem_inter.mpr ⟨hlt.1 hb,hb'⟩,hb⟩⟩,hq.avoids.mono inter_subset_left⟩
  have hw : SplitWitness r S (Q ∩ (A ∪ C)) :=
    ⟨⟨v,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvq,mem_union_right _ hvc⟩,hvs⟩⟩,
      ⟨u,mem_inter.mpr ⟨mem_inter.mpr ⟨huq,mem_union_left _ hua⟩,hus⟩⟩,
      hq.avoids.mono inter_subset_left⟩
  have hf : interface (Q ∩ (A ∪ C)) S ⊆ betweenEdges A C := by
    intro e he
    obtain ⟨b,hb,c,hc',rfl⟩ := (mem_filter.mp he).2
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
    obtain ⟨hc',hc''⟩ := mem_inter.mp hc'
    exact mem_betweenEdges_pair.mpr (.inr
      ⟨(mem_union.mp (mem_inter.mp hc').2).resolve_right (disjoint_left.mp hd hc''),
      (mem_union.mp (mem_inter.mp hb).2).resolve_left (fun h' =>
        hb' (hi (mem_inter.mpr ⟨(mem_inter.mp hb).1,h'⟩)))⟩)
  have hav := ((node_bounds a.hx a.h₁ ha).1).union (node_bounds a.hx a.h₁ hc).1
  exact ⟨hav,hw,hf,inside_side a.hx hs h hu ⟨u,mem_inter.mpr ⟨hus,hua⟩⟩ hd hf
    (interface_subset _ _) (larger_mass a.hx hq hav h.joint hw)⟩

theorem flip_between (A C : Shore n) : betweenEdges C A = betweenEdges A C := by
  ext e
  induction e using Sym2.ind
  simp only [mem_betweenEdges_pair]
  tauto

theorem Actual.larger_split (a : Actual d links) (hs : Small x r S) (hq : Small x r Q)
    (hlt : S ⊂ Q) :
    ∃ K, AvoidsRootEdge r K ∧ cutSum x K ≤ 2.017 ∧ SplitWitness r S (Q ∩ K) ∧
      (Disjoint (interface (Q ∩ K) S) B.marked ∨
       ∃ h : ↥B.family, interface (Q ∩ K) S ⊆ h.val ∧
         (S ⊆ (links h).U ∨ S ⊆ (links h).V)) := by
  let F := (hierarchy d r).nodes.filter fun K => SplitWitness r S (Q ∩ K)
  have ht : top r ∈ F := by
    refine mem_filter.mpr ⟨mem_insert_self _ _,?_⟩
    rw [inter_eq_left.mpr (sub_top.mpr hq.avoids)]
    exact ⟨sdiff_nonempty.mpr hlt.2,by rw [inter_eq_right.mpr hlt.1]; exact hs.nonempty,hq.avoids⟩
  obtain ⟨K,hk,hle⟩ := exists_min_image F card ⟨_,ht⟩
  obtain ⟨hn,hw⟩ := mem_filter.mp hk
  have hmin (W) (hW : W ∈ (hierarchy d r).nodes) (h : W ⊂ K) :
      ¬SplitWitness r S (Q ∩ W) :=
    fun hf => not_lt.mpr (hle _ (mem_filter.mpr ⟨hW,hf⟩)) (card_lt_card h)
  by_cases hd : Disjoint (interface (Q ∩ K) S) B.marked
  · obtain ⟨hk,hb⟩ := node_bounds a.hx a.h₁ hn
    exact ⟨K,hk,by linarith only [hb],hw,.inl hd⟩
  obtain ⟨e,he,hm⟩ := not_disjoint_iff.mp hd
  obtain ⟨H,hH,hh⟩ := mem_biUnion.mp hm
  let j : ↥B.family := ⟨H,hH⟩
  have hj : e ∈ betweenEdges (links j).A (links j).B := (links j).label ▸ hh
  obtain ⟨ha,hb⟩ := a.nodes j
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hj).2
  rcases mem_betweenEdges_pair.mp he with h | h
  · obtain ⟨hav,hsp,hsub,hout⟩ := split_orientation a hs hq hlt hn hmin hb ha
      (links j).marked.flip (links j).right hv hu h.2 h.1
    refine ⟨_,hav,(links j).marked.flip.joint,hsp,.inr ⟨j,?_,.inr hout⟩⟩
    exact hsub.trans ((flip_between (links j).A (links j).B).trans (links j).label.symm).subset
  obtain ⟨hav,hsp,hsub,hout⟩ := split_orientation a hs hq hlt hn hmin ha hb
    (links j).marked (links j).left hu hv h.2 h.1
  exact ⟨_,hav,(links j).marked.joint,hsp,.inr ⟨j,hsub.trans (links j).label.symm.subset,.inl hout⟩⟩

end RecursiveTSP.Classification
