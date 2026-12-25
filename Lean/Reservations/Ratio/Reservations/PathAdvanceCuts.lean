import Reservations.PathAdvanceCover
import Reservations.PathBonds

/-!
# Partial deletions in the block deficit bound

Choose a different system of connected pieces in each block. Deleting
connections between these pieces uses only the mass of the crossing
edges. The choices are simultaneous, including in blocks meeting at
articulation points.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open Paths.Search
set_option maxHeartbeats 3500000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}

def cutGain (J : Finset (Piece n)) (H : Labels q.final.card) :=
  (J.card:ℝ) - 1 - H.card -
    ∑ e ∈ q.blockEdges J \ induced (q.blockEdges J) H, Incidence.mass x q.U e

def cutDeficit (J : Finset (Piece n)) :=
  ((q.blockEdges J).powerset.image (q.cutGain J)).max'
    ⟨_,mem_image_of_mem _ (mem_powerset.mpr (empty_subset _))⟩

theorem cutDeficit_ge (hs : H ⊆ q.blockEdges J) : q.cutGain J H ≤ q.cutDeficit J :=
  le_max' _ _ (mem_image_of_mem _ (mem_powerset.mpr hs))

theorem cutDeficit_at (J) : ∃ H ⊆ q.blockEdges J, q.cutGain J H = q.cutDeficit J := by
  obtain ⟨H,h,e⟩ := mem_image.mp (show q.cutDeficit J ∈
    (q.blockEdges J).powerset.image (q.cutGain J) from max'_mem _ _)
  exact ⟨H,mem_powerset.mp h,e⟩

theorem cutDeficit_nn (hj : J ∈ q.blocks.blocks) : 0 ≤ q.cutDeficit J := by
  obtain ⟨B⟩ := q.block_trees
  have h := B.best J hj
  have hc : (B.tree J).card + (1:ℝ) = J.card := by exact_mod_cast q.basis_card hj h.toForest
  have he : q.blockEdges J ⊆ induced (q.blockEdges J) (B.tree J) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      refine mem_filter.mpr ⟨he,?_⟩
      change (edgeGraph (B.tree J)).Reachable i j
      rw [h.reach]
      exact (edgeGraph_adj.mpr ⟨he,fun eq =>
        (q.mem_F.mp (q.block_sub _ he)).ne (congrArg q.U eq)⟩).reachable
  refine le_trans ?_ (q.cutDeficit_ge h.sub)
  rw [cutGain,sdiff_eq_empty_iff_subset.mpr he,sum_empty]
  linarith only [hc]

theorem deficiency_le_cut (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) :
    q.deficiency J ≤ q.cutDeficit J := by
  refine max_le (le_trans ?_ (q.cutDeficit_ge (empty_subset _))) (q.cutDeficit_nn hj)
  rw [cutGain,card_empty,Nat.cast_zero,sub_zero]
  refine sub_le_sub le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
  intro e _ _
  induction e using Sym2.ind
  exact pairSum_nonneg hx.1 _ _

theorem cutDeficit_budget (hx : x ∈ subtourLP n) :
    (∑ s ∈ q.steps, (s.increase R : ℝ)) +
      (∑ J ∈ q.blocks.blocks, q.cutDeficit J) ≤ q.D/2 := by
  choose H hH he using q.cutDeficit_at
  let Q := q.blocks.blocks.biUnion H
  let C := fun J => q.blockEdges J \ induced (q.blockEdges J) (H J)
  have sub : Q ⊆ q.F := by
    intro e h
    obtain ⟨J,_,hj⟩ := mem_biUnion.mp h
    exact q.block_sub _ (hH _ hj)
  have cross : q.F \ induced q.F Q ⊆ q.blocks.blocks.biUnion C := by
    intro e h
    obtain ⟨hf,hn⟩ := mem_sdiff.mp h
    have h' := hf
    rw [← q.block_partition] at h'
    obtain ⟨J,hj,hb⟩ := mem_biUnion.mp h'
    refine mem_biUnion.mpr ⟨J,hj,mem_sdiff.mpr ⟨hb,fun hi => hn (mem_filter.mpr ⟨hf,?_⟩)⟩⟩
    have hs : H J ⊆ Q := fun _ h => mem_biUnion.mpr ⟨J,hj,h⟩
    induction e using Sym2.ind with
    | _ i j =>
      exact (show (edgeGraph (H J)).Reachable i j from (mem_filter.mp hi).2).mono
        (edgeGraph_mono hs)
  have hd : (↑q.blocks.blocks : Set _).PairwiseDisjoint C :=
    fun _ hj _ hk hn => (q.disjoint_blocks hj hk hn).mono sdiff_subset sdiff_subset
  have hm := sum_le_sum_of_subset_of_nonneg (f := Incidence.mass x q.U) cross
    (fun e _ _ => by induction e using Sym2.ind; exact pairSum_nonneg hx.1 _ _)
  rw [sum_biUnion hd] at hm
  have rank : (q.final.card:ℝ) ≤ (∑ J ∈ q.blocks.blocks, ((H J).card:ℝ)) + numComp Q := by
    obtain ⟨T,ht,_⟩ := extend (sub.trans q.F_sub) (empty_subset _)
      (by rw [edgeGraph_empty]; exact SimpleGraph.isAcyclic_bot)
    have h := card_add_numComp_of_isAcyclic (ht.sub.trans (sub.trans q.F_sub)) ht.acyclic
    rw [numComp_eq_of_reachable_eq ht.reach] at h
    have h' : q.final.card ≤ (∑ J ∈ q.blocks.blocks, (H J).card) + numComp Q :=
      h.ge.trans (Nat.add_le_add_right ((card_le_card ht.sub).trans card_biUnion_le) _)
    exact_mod_cast h'
  obtain ⟨B⟩ := q.block_trees
  have size : (∑ J ∈ q.blocks.blocks, ((J.card:ℝ)-1)) + numComp q.F = q.final.card := by
    have ht : ∀ J ∈ q.blocks.blocks, (J.card:ℝ)-1 = (B.tree J).card := by
      intro J hj
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (q.basis_card hj (B.best J hj).toForest).symm
    have h := B.count
    rw [BlockTrees.all,card_biUnion B.disjoint] at h
    rw [sum_congr rfl ht]
    exact_mod_cast h
  have h := search_rank hx (card_pos.mpr q.final_nonempty) q.U
    (fun i => (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty)
    (fun i j h => R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))) q.F_sub sub
    (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
  have hh : (∑ i, Incidence.missing x q.U q.F i) = ∑ V ∈ q.final, q.loss V := by
    simp_rw [q.missing_eq]
    exact q.reindex q.loss
  rw [← q.pieces_card,q.piece_count] at size
  rw [hh,sum_empty,sub_zero] at h
  simp only [← he,cutGain,sum_sub_distrib] at *
  unfold D
  linarith only [size,rank,hm,h]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.cutDeficit_budget
