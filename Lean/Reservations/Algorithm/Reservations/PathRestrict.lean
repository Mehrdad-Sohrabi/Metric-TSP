import Reservations.PathBlockTrees

/-! # An arbitrary spanning forest restricts to a tree of every block -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T : Labels q.final.card}

def portion (T : Labels q.final.card) (J : Finset (Piece n)) := T ∩ q.blockEdges J

theorem portion_disjoint (T : Labels q.final.card) :
    (↑q.blocks.blocks : Set _).PairwiseDisjoint (q.portion T) :=
  fun _ hj _ hk hn => (q.disjoint_blocks hj hk hn).mono inter_subset_right inter_subset_right

theorem portion_all (h : T ⊆ q.F) : q.blocks.blocks.biUnion (q.portion T) = T := by
  ext e
  refine ⟨fun he => ?_,fun he => ?_⟩
  · obtain ⟨_,_,h⟩ := mem_biUnion.mp he
    exact (mem_inter.mp h).1
  have hf := h he
  rw [← q.block_partition] at hf
  obtain ⟨J,hj,h'⟩ := mem_biUnion.mp hf
  exact mem_biUnion.mpr ⟨J,hj,mem_inter.mpr ⟨he,h'⟩⟩

theorem portion_sum (h : T ⊆ q.F) (f : Label q.final.card → ℝ) :
    (∑ J ∈ q.blocks.blocks, ∑ e ∈ q.portion T J, f e) = ∑ e ∈ T, f e := by
  rw [← sum_biUnion (q.portion_disjoint T),q.portion_all h]

theorem portion_forest (ht : Forest T q.F) (hj : J ∈ q.blocks.blocks) :
    Forest (q.portion T J) (q.blockEdges J) := by
  have ex : ∀ D ∈ q.blocks.blocks, ∃ A, Forest A (q.blockEdges D) ∧ q.portion T D ⊆ A :=
    fun D _ => extend ((q.block_sub D).trans q.F_sub) inter_subset_right
      (isAcyclic_of_subset inter_subset_left ht.acyclic)
  choose! F hF hsub using ex
  have hd : (↑q.blocks.blocks : Set _).PairwiseDisjoint F :=
    fun _ ha _ hb h => (q.disjoint_blocks ha hb h).mono (hF _ ha).sub (hF _ hb).sub
  have bound : (q.blocks.blocks.biUnion F).card + numComp q.F = q.final.card := by
    rw [card_biUnion hd,← q.pieces_card,pieces]
    refine Eq.trans ?_ q.blocks.rank
    congr 1
    refine sum_congr rfl fun D hD => ?_
    have h := q.basis_card hD (hF D hD)
    omega
  have count := card_add_numComp_of_isAcyclic (ht.sub.trans q.F_sub) ht.acyclic
  rw [numComp_eq_of_reachable_eq ht.reach] at count
  have eq : T = q.blocks.blocks.biUnion F := by
    apply eq_of_subset_of_card_le _ (Nat.add_right_cancel (bound.trans count.symm)).le
    nth_rw 1 [← q.portion_all ht.sub]
    exact biUnion_mono hsub
  have le : F J ⊆ q.portion T J := fun _ he => mem_inter.mpr ⟨eq.symm ▸
    (mem_biUnion.mpr ⟨J,hj,he⟩ : _ ∈ q.blocks.blocks.biUnion F),(hF J hj).sub he⟩
  rw [Subset.antisymm (hsub J hj) le]
  exact hF J hj

namespace BlockTrees
variable {q} (B : BlockTrees q)

theorem fixed_partial (hj : J ∈ q.blocks.blocks) : B.heavy J ⊆ B.fixed :=
  fun _ he => mem_biUnion.mpr ⟨J,hj,he⟩

theorem fixed_independent : (edgeGraph B.fixed).IsAcyclic :=
  isAcyclic_of_subset B.fixed_sub B.forest.acyclic

theorem fixed_on (ht : B.fixed ⊆ T) (hj : J ∈ q.blocks.blocks) :
    B.heavy J ⊆ q.portion T J :=
  fun _ he => mem_inter.mpr ⟨ht (B.fixed_partial hj he),(mem_inter.mp ((B.basis J hj).sub he)).2⟩

theorem fixed_supported : B.fixed ⊆ q.heavyEdges := by
  intro e he
  obtain ⟨J,hj,he⟩ := mem_biUnion.mp he
  exact (mem_inter.mp ((B.basis _ hj).sub he)).1

end BlockTrees

end Reservations.Bands.Region.Schedule
