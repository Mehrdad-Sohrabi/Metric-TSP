import Reservations.PathInactiveStar
import Reservations.PathSimpleBlocks

/-!
# Section 6.5, starting the inactive-block extension with a marked star

Keep its three core edges and extend first by direct edges incident
to marks. The component count gives the number of additional direct
edges before completing the tree. All retained labels are actual
adjacencies of the block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global Paths.Search
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U V : Piece n}

theorem core_direct (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : ¬q.active J) (o : q.Orientation ∅ J) (hu : U ∈ q.marked J)
    (hv : V ∈ usable R.graph J U) :
    (q.indexed (o.edges 0)).Adj U V := by
  have hs := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨i,rfl⟩ := q.U_onto (hs (mem_filter.mp hu).1)
  obtain ⟨j,rfl⟩ := q.U_onto (hs (mem_usable.mp hv).1)
  have hvO : q.U j ∉ q.ordinary :=
    fun h => ha ⟨_,mem_inter.mpr ⟨(mem_usable.mp hv).1,h⟩⟩
  have hne : i ≠ j := fun h => (mem_usable.mp hv).2.1.ne (congrArg q.U h)
  have hf := q.mem_F.mpr (mem_usable.mp hv).2.1
  have hr : ¬ Paths.Search.joined ∅ s(i,j) := by
    change ¬ (edgeGraph (∅:Labels q.final.card)).Reachable i j
    rw [edgeGraph_empty,reachable_bot]
    exact hne
  have hd : s(i,j) ∈ q.directEdges ∅ J :=
    mem_filter.mpr ⟨hf,hr,_,hu,_,hv,hvO,rfl⟩
  have hp := o.price_ge hd (show q.U i ∈ s(q.U i,q.U j) from Sym2.mem_iff.mpr (.inl rfl))
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr
    ⟨mem_filter.mpr ⟨hd,(q.height_range hx hq hj _).1.trans hp⟩,hne⟩)

theorem star_in_direct (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : ¬q.active J) (o : q.Orientation ∅ J) (hu : U ∈ q.marked J) :
    ∃ A ⊆ o.edges 0, (edgeGraph A).IsAcyclic ∧ A.card = 3 ∧
      (∑ e ∈ A, q.cap e) = cappedStar (R:=R) J U := by
  obtain ⟨i,hi⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp hu).1)
  letI : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! e he using fun V hv => OnTree.realizes (q.core_direct hx hq hj ha o hu (V:=V) hv)
  let L := usable R.graph J U
  have hin : Set.InjOn e L := by
    intro V hv W hw hh
    have h : s(U,V) = s(U,W) :=
      (he V hv).2.symm.trans ((congrArg (Sym2.map q.U) hh).trans (he W hw).2)
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    exact (mem_usable.mp hv).2.1.ne h.2.symm |>.elim
  have hsub : L.image e ⊆ q.incidentStar J U := by
    intro b hb
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨o.edge_sub _ (he V hv).1,by rw [(he V hv).2];simp⟩
  refine ⟨L.image e,image_subset_iff.mpr (fun V hv => (he V hv).1),
    isAcyclic_of_subset hsub (q.star_acyclic (mem_filter.mp hj).1 (mem_filter.mp hu).1),
    (card_image_iff.mpr hin).trans (mem_filter.mp hu).2.2.2.1,?_⟩
  rw [sum_image hin]
  exact sum_congr rfl fun V hv => by rw [cap,q.oriented_mass (he V hv).2]

namespace BlockTrees
variable {q} (B : BlockTrees q)

theorem star_extend (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : ¬q.active J) (hu : U ∈ q.marked J) :
    ∃ k : ℕ, J.card ≤ k + 2 + max 2 (J.card - (q.marked J).card) ∧
      cappedStar (R:=R) J U + 0.428*k ≤ B.capTotal J := by
  have hb := (mem_filter.mp hj).1
  have hf := (q.block_sub J).trans q.F_sub
  obtain ⟨o⟩ := q.orientation ∅ hx hq hj
  obtain ⟨A,hA,acy,card,paid⟩ := q.star_in_direct hx hq hj ha o hu
  have hh := B.basis _ hb
  rw [B.inactive_empty hb ha] at hh
  have hc := q.mark_component_cap hx hq hj hh o ⟨U,hu⟩
  rw [empty_union,q.inactive_terminals ha] at hc
  obtain ⟨S,hS,hs⟩ := extend ((o.edge_sub 0).trans hf) hA acy
  have h₁ := q.local_graph_count (q.blocks.sub _ hb) hS
    (fun _ _ he => (q.block_mem.mp (o.edge_sub 0 he)).2)
    ((o.edge_sub 0).trans (q.block_sub J))
  obtain ⟨T,hT,hst⟩ := extend hf (hS.sub.trans (o.edge_sub 0)) hS.acyclic
  have h₂ := (B.best J hb).best T hT (by rw [B.inactive_empty hb ha];exact empty_subset _)
  rw [B.inactive_empty hb ha,sdiff_empty,sdiff_empty] at h₂
  have h₃ := card_sdiff_add_card_eq_card hs
  refine ⟨(S \ A).card,by omega,?_⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hst
    (fun _ _ _ => q.cap_nn hx _)).trans h₂)
  rw [← paid,← sum_sdiff hs,add_comm, mul_comm (0.428:ℝ),← nsmul_eq_mul,← sum_const]
  exact add_le_add (sum_le_sum (fun _ he =>
    q.direct_cap hx hq hj (mem_filter.mp (hS.sub (mem_sdiff.mp he).1)).1)) le_rfl

end BlockTrees
end Reservations.Bands.Region.Schedule
