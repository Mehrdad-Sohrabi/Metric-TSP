import Reservations.PathBlockBasis

/-!
# Assembling the covering tree on the residual graph
Heavy bases are chosen block by block. Because distinct blocks share
at most one child, the union of their covering trees has full rank
and is acyclic. No component-count estimate is assumed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J K : Finset (Piece n)}

structure BlockTrees (q : Schedule R R.children) where
  heavy : Finset (Piece n) → Labels q.final.card
  tree : Finset (Piece n) → Labels q.final.card
  basis : ∀ J ∈ q.blocks.blocks, Forest (heavy J) (q.heavyPool J)
  best : ∀ J ∈ q.blocks.blocks, Covers (tree J) (q.blockEdges J) (heavy J) q.cap

theorem extend_bases (H : Finset (Piece n) → Labels q.final.card)
    (hh : ∀ J ∈ q.blocks.blocks, Forest (H J) (q.heavyPool J)) :
    ∃ B : BlockTrees q, B.heavy = H := by
  have ex : ∀ J ∈ q.blocks.blocks, ∃ T, Covers T (q.blockEdges J) (H J) q.cap :=
    fun J hJ => q.block_cover ((hh _ hJ).sub.trans inter_subset_right) (hh _ hJ).acyclic
  choose! T ht using ex
  exact ⟨⟨H,T,hh,ht⟩,rfl⟩

theorem block_trees : Nonempty (BlockTrees q) := by
  choose H h using q.basis
  obtain ⟨B,_⟩ := q.extend_bases H (fun _ _ => h _)
  exact ⟨B⟩

namespace BlockTrees
variable {q} (B : BlockTrees q)

def all := q.blocks.blocks.biUnion B.tree
def fixed := q.blocks.blocks.biUnion B.heavy

theorem contained (hj : J ∈ q.blocks.blocks) : B.tree J ⊆ B.all :=
  fun _ he => mem_biUnion.mpr ⟨J,hj,he⟩

theorem fixed_sub : B.fixed ⊆ B.all := by
  intro e he
  obtain ⟨K,hk,he⟩ := mem_biUnion.mp he
  exact B.contained hk ((B.best _ hk).keeps he)

theorem disjoint : (↑q.blocks.blocks : Set _).PairwiseDisjoint B.tree := by
  intro J hJ K hK hne
  exact (q.disjoint_blocks hJ hK hne).mono (B.best J hJ).sub (B.best K hK).sub

theorem sub : B.all ⊆ q.F := by
  intro e he
  obtain ⟨K,hk,he⟩ := mem_biUnion.mp he
  exact q.block_sub K ((B.best _ hk).sub he)

theorem count : B.all.card + numComp q.F = q.final.card := by
  rw [all,card_biUnion B.disjoint,← q.pieces_card,pieces]
  refine Eq.trans ?_ q.blocks.rank
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  have h := q.basis_card hJ (B.best _ hJ).toForest
  omega

theorem reach : (edgeGraph B.all).Reachable = (edgeGraph q.F).Reachable := by
  funext i j
  apply propext
  refine ⟨fun h => h.mono (edgeGraph_mono B.sub),fun h => ?_⟩
  refine propagate_reachable h ((edgeGraph B.all).Reachable i) (.refl _) ?_
  intro a b ha he
  obtain ⟨he,hn⟩ := edgeGraph_adj.mp he
  rw [← q.block_partition] at he
  obtain ⟨J,hJ,he⟩ := mem_biUnion.mp he
  have hr : (edgeGraph (B.tree J)).Reachable a b := by
    rw [(B.best J hJ).reach]
    exact (edgeGraph_adj.mpr ⟨he,hn⟩).reachable
  exact ha.trans (hr.mono (edgeGraph_mono (B.contained hJ)))

theorem forest : Forest B.all q.F := by
  obtain ⟨A,hA,_⟩ := extend (B.sub.trans q.F_sub) (empty_subset _)
    (by rw [edgeGraph_empty]; exact SimpleGraph.isAcyclic_bot)
  have h := card_add_numComp_of_isAcyclic (hA.sub.trans (B.sub.trans q.F_sub)) hA.acyclic
  rw [numComp_eq_of_reachable_eq (hA.reach.trans B.reach)] at h
  have he : A = B.all := eq_of_subset_of_card_le hA.sub
    (Nat.add_right_cancel (B.count.trans h.symm)).le
  exact ⟨B.sub,he ▸ hA.acyclic,B.reach⟩

end BlockTrees
end Reservations.Bands.Region.Schedule
