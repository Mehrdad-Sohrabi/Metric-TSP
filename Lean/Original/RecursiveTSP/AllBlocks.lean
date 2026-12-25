import RecursiveTSP.ConnectedBlocks

/-! Combining the connected decompositions, including isolated vertices. -/
noncomputable section
namespace RecursiveTSP.Price.Exposure
open Finset Classical
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A J : Finset V}

namespace Decomposition

theorem size_two (D : Decomposition G A) (hj : J ∈ D.blocks) : 2 ≤ J.card := by
  rcases D.cases J hj with h | h
  · exact h.1.ge
  · exact (show 2 ≤ 3 by omega).trans h.size

theorem nonempty (D : Decomposition G A) (hj : J ∈ D.blocks) : J.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (D.size_two hj))

end Decomposition

variable {C K : Finset V} {u v : V}

theorem component_sub (hc : C ∈ clusters G A) : C ⊆ A := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hc
  exact filter_subset _ _

theorem component_connected (hc : C ∈ clusters G A) : connectedOn G C := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  exact cluster_connected G hu

theorem component_nonempty (hc : C ∈ clusters G A) : C.Nonempty := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  exact ⟨_,cluster_self G hu⟩

theorem component_eq (hc : C ∈ clusters G A) (hu : u ∈ C) : C = cluster G A u := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  exact cluster_eq hu

theorem component_adj (hc : C ∈ clusters G A) (hu : u ∈ C)
    (hv : v ∈ A) (hadj : G.Adj u v) : v ∈ C := by
  rw [component_eq hc hu]
  exact (mem_erase.mp (adjacent_mem (component_sub hc hu) hv hadj)).2

theorem component_id (hc : C ∈ clusters G A) (hu : u ∈ C) : cluster G C u = C :=
  Subset.antisymm (filter_subset _ _) fun v hv =>
    mem_cluster.mpr ⟨hv,component_connected hc u hu v hv⟩

theorem component_single (hc : C ∈ clusters G A) : clusters G C = {C} := by
  obtain ⟨u,hu⟩ := component_nonempty hc
  ext K
  rw [clusters,mem_image,mem_singleton]
  exact ⟨fun ⟨v,hv,hv'⟩ => hv'.symm.trans (component_id hc hv),
    fun h => ⟨u,hu,(component_id hc hu).trans h.symm⟩⟩

theorem components_split (G : SimpleGraph V) (A : Finset V) :
    ∑ C : ↥(clusters G A), C.val.card = A.card := by
  have hu : (clusters G A).biUnion id = A := by
    ext u
    rw [mem_biUnion]
    exact ⟨fun ⟨_,hc,hu⟩ => component_sub hc hu,
      fun h => ⟨_,mem_image_of_mem _ h,cluster_self G h⟩⟩
  have hd : (↑(clusters G A) : Set (Finset V)).PairwiseDisjoint id := by
    intro C hC K hK hne
    exact disjoint_left.mpr fun _ hu hv =>
      hne ((component_eq hC hu).trans (component_eq hK hv).symm)
  rw [← sum_subtype (clusters G A) (fun _ => Iff.rfl) card]
  exact (card_biUnion hd).symm.trans (congrArg card hu)

private theorem component_bridge (hc : C ∈ clusters G A) (hu : u ∈ C)
    (h : ¬ ((remaining G C).deleteEdges {s(u,v)}).Reachable u v) :
    ¬ ((remaining G A).deleteEdges {s(u,v)}).Reachable u v := by
  intro hr
  let M := (remaining G C).deleteEdges {s(u,v)}
  refine h (propagate_reachable hr (fun t => t ∈ C ∧ M.Reachable u t)
    ⟨hu,SimpleGraph.Reachable.refl _⟩ ?_).2
  intro s t hs he
  obtain ⟨he,hne⟩ := SimpleGraph.deleteEdges_adj.mp he
  have ht := component_adj hc hs.1 he.2.2 he.1
  have hst : M.Adj s t := SimpleGraph.deleteEdges_adj.mpr ⟨⟨he.1,hs.1,ht⟩,hne⟩
  exact ⟨ht,hs.2.trans hst.reachable⟩

/-- A block decomposition exists for every induced subgraph. -/
theorem decompose (G : SimpleGraph V) (A : Finset V) : Nonempty (Decomposition G A) := by
  let I := ↥(clusters G A)
  let d (i : I) := Classical.choice (decompose_connected G i.val
    (component_nonempty i.property) (component_connected i.property))
  let F (i : I) := (d i).blocks
  have eq (i j : I) {u : V} (hi : u ∈ i.val) (hj : u ∈ j.val) : i = j :=
    Subtype.ext ((component_eq i.property hi).trans (component_eq j.property hj).symm)
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ hne
    refine disjoint_left.mpr fun J hi hj => ?_
    obtain ⟨u,hu⟩ := (d i).nonempty hi
    exact hne (eq i j ((d i).sub J hi hu) ((d j).sub J hj hu))
  refine ⟨⟨univ.biUnion F,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro J hJ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    exact ((d i).sub J hi).trans (component_sub i.property)
  · intro J hJ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    exact (d i).cases J hi
  · rw [sum_biUnion hd,← components_split G A]
    have hcard : (clusters G A).card = ∑ _ : I, (1 : ℕ) := by
      simp [I]
    rw [hcard,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h := (d i).rank
    rw [component_single i.property,card_singleton] at h
    exact h
  · intro J hJ K hK hne
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hK
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain rfl := eq i j ((d i).sub J hi (mem_inter.mp hu).1)
      ((d j).sub K hj (mem_inter.mp hu).2)
    exact card_le_one.mp ((d i).meet J hi K hj hne) u hu v hv
  · intro u hu v hv hadj
    let i : I := ⟨_,mem_image_of_mem _ hu⟩
    have hi : u ∈ i.val := cluster_self G hu
    obtain ⟨J,hJ,h₁,h₂⟩ := (d i).cover u hi v (component_adj i.property hi hv hadj) hadj
    exact ⟨J,mem_biUnion.mpr ⟨i,mem_univ _,hJ⟩,h₁,h₂⟩
  · intro J hJ u hu hconn v hv hadj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    have hm := (d i).sub J hi hu
    refine (d i).absorb J hi u hu ?_ v (component_adj i.property hm hv hadj) hadj
    rw [component_id i.property hm,component_eq i.property hm]
    exact hconn
  · intro J hJ h₂ u hu v hv hadj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hJ
    exact component_bridge i.property ((d i).sub J hi hu)
      ((d i).bridge J hi h₂ u hu v hv hadj)

end RecursiveTSP.Price.Exposure
