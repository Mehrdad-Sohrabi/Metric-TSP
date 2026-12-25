import Reservations.PathBlockTrees
import Reservations.PathSearchBill

/-!
# Paying deficient blocks and bridges together

Delete an arbitrary set of entire blocks from the residual forest. The
rank decrease is the sum of their ranks. All labels of every undeleted
block remain internal to the new components, so the cut inequality can
use only the mass of deleted blocks. Selecting exactly the positive
deficits proves the simultaneous allowance in Section 6.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic Paths.Search
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {S : Finset (Finset (Piece n))}
  {J : Finset (Piece n)}

def blockMass (q : Schedule R R.children) (J : Finset (Piece n)) :=
  ∑ e ∈ q.blockEdges J, Incidence.mass x q.U e

def deficiency (q : Schedule R R.children) (J : Finset (Piece n)) :=
  max ((J.card:ℝ) - 1 - q.blockMass J) 0

namespace BlockTrees

variable (B : BlockTrees q)

def after (S : Finset (Finset (Piece n))) :=
  (q.blocks.blocks \ S).biUnion B.tree

theorem after_sub (S) : B.after S ⊆ B.all := by
  intro e he
  obtain ⟨J,hj,he⟩ := mem_biUnion.mp he
  exact B.contained (mem_sdiff.mp hj).1 he

theorem after_rank (hS : S ⊆ q.blocks.blocks) :
    numComp (B.after S) = numComp q.F + ∑ J ∈ S, (B.tree J).card := by
  have hs := B.after_sub S
  have h₁ := card_add_numComp_of_isAcyclic (hs.trans (B.sub.trans q.F_sub))
    (isAcyclic_of_subset hs B.forest.acyclic)
  have h₂ := B.count
  have hd : (↑(q.blocks.blocks \ S) : Set _).PairwiseDisjoint B.tree :=
    fun J hJ K hK => B.disjoint (mem_sdiff.mp hJ).1 (mem_sdiff.mp hK).1
  rw [after,card_biUnion hd] at h₁
  rw [all,card_biUnion B.disjoint,← sum_sdiff hS] at h₂
  unfold after
  omega

theorem after_crossing (S) :
    q.F \ induced q.F (B.after S) ⊆ S.biUnion q.blockEdges := by
  intro e he
  obtain ⟨hf,hn⟩ := mem_sdiff.mp he
  have hm := hf
  rw [← q.block_partition] at hm
  obtain ⟨J,hJ,h⟩ := mem_biUnion.mp hm
  by_cases hjs : J ∈ S
  · exact mem_biUnion.mpr ⟨J,hjs,h⟩
  have sub : B.tree J ⊆ B.after S := fun _ ha =>
    mem_biUnion.mpr ⟨J, mem_sdiff.mpr ⟨hJ,hjs⟩,ha⟩
  exfalso
  apply hn
  refine mem_filter.mpr ⟨hf,?_⟩
  induction e using Sym2.ind with
  | _ i j =>
    have hr : (edgeGraph (B.tree J)).Reachable i j := by
      rw [(B.best J hJ).reach]
      exact (edgeGraph_adj.mpr ⟨h,fun eq => (q.mem_F.mp hf).ne (congrArg q.U eq)⟩).reachable
    exact hr.mono (edgeGraph_mono sub)

include B in
/-- The cut bound is simultaneous for any collection of blocks. -/
theorem deleted_cost (hx : x ∈ subtourLP n) (hS : S ⊆ q.blocks.blocks) :
    (∑ s ∈ q.steps, (s.increase R : ℝ)) +
      (∑ J ∈ S, ((J.card:ℝ) - 1 - q.blockMass J)) ≤ q.D/2 := by
  have h := search_rank hx (card_pos.mpr q.final_nonempty) q.U
    (fun i => (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty)
    (fun i j h => R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))) q.F_sub ((B.after_sub S).trans B.sub)
    (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
  have hh : (∑ i, Incidence.missing x q.U q.F i) = ∑ V ∈ q.final, q.loss V := by
    simp_rw [q.missing_eq]
    exact q.reindex q.loss
  have hd : (↑S : Set _).PairwiseDisjoint q.blockEdges :=
    fun J hJ K hK => q.disjoint_blocks (hS hJ) (hS hK)
  have nn (e) : 0 ≤ Incidence.mass x q.U e := by
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  have hm := sum_le_sum_of_subset_of_nonneg (B.after_crossing S) (fun e _ _ => nn e)
  rw [sum_biUnion hd] at hm
  have he : (∑ J ∈ S, ((B.tree J).card:ℝ)) = ∑ J ∈ S, ((J.card:ℝ)-1) := by
    refine sum_congr rfl fun J hJ => ?_
    rw [eq_sub_iff_add_eq]
    exact_mod_cast q.basis_card (hS hJ) (B.best J (hS hJ)).toForest
  rw [B.after_rank hS,Nat.cast_add,Nat.cast_sum,he,← q.pieces_card,q.piece_count,
    hh,sum_empty,sub_zero] at h
  rw [sum_sub_distrib]
  unfold blockMass D
  linarith only [h,hm]

end BlockTrees

theorem deficiency_budget (q : Schedule R R.children) (hx : x ∈ subtourLP n) :
    (∑ s ∈ q.steps, (s.increase R : ℝ)) +
      (∑ J ∈ q.blocks.blocks, q.deficiency J) ≤ q.D/2 := by
  obtain ⟨B⟩ := q.block_trees
  let S := q.blocks.blocks.filter fun J => 0 < (J.card:ℝ) - 1 - q.blockMass J
  have eq : (∑ J ∈ q.blocks.blocks, q.deficiency J) =
      ∑ J ∈ S, ((J.card:ℝ) - 1 - q.blockMass J) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun J _ => ?_
    unfold deficiency
    split
    · rename_i h
      exact max_eq_left h.le
    · exact max_eq_right (le_of_not_gt (by assumption))
  rw [eq]
  exact B.deleted_cost hx (filter_subset _ _)

end Reservations.Bands.Region.Schedule

