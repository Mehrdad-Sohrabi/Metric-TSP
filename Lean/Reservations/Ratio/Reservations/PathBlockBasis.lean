import Reservations.PathRankLayer

/-!
# Forests in the individual graph blocks
The block edges partition the entire residual graph. A basis of any
one block has exactly one fewer edge than the number of its children.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J K : Finset (Piece n)}
  {i j : Fin q.final.card} {H : Labels q.final.card}

theorem block_mem :
    s(i,j) ∈ q.blockEdges J ↔ s(i,j) ∈ q.F ∧ q.U i ∈ J ∧ q.U j ∈ J := by
  rw [blockEdges,mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2 _ (Sym2.mem_iff.mpr (.inl rfl)),
      h.2 _ (Sym2.mem_iff.mpr (.inr rfl))⟩
  rintro ⟨h,hi,hj⟩
  refine ⟨h,fun k hk => ?_⟩
  rcases Sym2.mem_iff.mp hk with rfl|rfl
  · exact hi
  exact hj

theorem block_partition : q.blocks.blocks.biUnion q.blockEdges = q.F := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    rw [mem_biUnion]
    refine ⟨fun ⟨J,_,he⟩ => q.block_sub J he,fun he => ?_⟩
    obtain ⟨J,hj,h₁,h₂⟩ := q.blocks.cover _ (q.U_mem i) _ (q.U_mem j) (q.mem_F.mp he)
    exact ⟨J,hj,q.block_mem.mpr ⟨he,h₁,h₂⟩⟩

theorem disjoint_blocks : (↑q.blocks.blocks : Set _).PairwiseDisjoint q.blockEdges := by
  intro J hJ K hK hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨h,h₁,h₂⟩ := q.block_mem.mp he
    obtain ⟨_,h₁',h₂'⟩ := q.block_mem.mp hf
    exact (q.mem_F.mp h).ne (card_le_one.mp (q.blocks.meet _ hJ _ hK hne) _
      (mem_inter.mpr ⟨h₁,h₁'⟩) _ (mem_inter.mpr ⟨h₂,h₂'⟩))

theorem block_connected (hj : J ∈ q.blocks.blocks) : connectedOn (q.indexed (q.blockEdges J)) J := by
  have hc := (q.blocks.cases _ hj).elim And.right Biconnected.connected
  intro U hu V hv
  refine (hc _ hu _ hv).mono ?_
  intro a b h
  obtain ⟨h,ha,hb⟩ := h
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ hj ha)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ hj hb)
  exact ⟨q.adj_of_mem (q.block_sub _) (q.block_mem.mpr ⟨q.mem_F.mpr h,ha,hb⟩),ha,hb⟩

theorem one_block (hj : J ∈ q.blocks.blocks) : (clusters (q.indexed (q.blockEdges J)) J).card = 1 := by
  let G := q.indexed (q.blockEdges J)
  obtain ⟨a,ha⟩ := q.blocks.nonempty hj
  have he : cluster G J a = J := Subset.antisymm (fun _ h => (mem_cluster.mp h).1) fun b hb =>
    mem_cluster.mpr ⟨hb,q.block_connected hj _ ha _ hb⟩
  have hm : J ∈ clusters G J := mem_image.mpr ⟨a,ha,he⟩
  exact card_eq_one.mpr ⟨J,component_single hm⟩

theorem basis_card (hj : J ∈ q.blocks.blocks) (hh : Forest H (q.blockEdges J)) :
    H.card + 1 = J.card := by
  have h := card_add_numComp_of_isAcyclic (hh.sub.trans ((q.block_sub J).trans q.F_sub)) hh.acyclic
  rw [numComp_eq_of_reachable_eq hh.reach,q.local_numComp (q.blocks.sub J hj) Subset.rfl,
    q.one_block hj] at h
  have he := card_sdiff_add_card_eq_card (q.blocks.sub J hj)
  omega

end Reservations.Bands.Region.Schedule
