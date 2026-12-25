import Reservations.PathMarkedRank

/-!
# Parity and occupancy at the marked terminals
Each marked terminal has three incidences in the core. All other
children have two if every terminal is marked.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A : Finset (Piece n)} {U V W : Piece n}

def allCore (J) :=
  (q.blockEdges J).filter fun e => ∃ i j, e = s(i,j) ∧ (core R.graph J).Adj (q.U i) (q.U j)

theorem neighbors_allCore (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) :
    J.filter ((q.indexed (q.allCore J)).Adj U) = usable R.graph J U := by
  ext V
  rw [mem_filter,mem_usable]
  constructor
  · rintro ⟨hv,i,j,rfl,rfl,h⟩
    obtain ⟨_,i',j',he,hh⟩ := mem_filter.mp (edgeGraph_adj.mp h).1
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hv,hh⟩
    exact ⟨hv,hh.symm⟩
  rintro ⟨hv,hadj,hcon⟩
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ hj hu)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ hj hv)
  have he : s(i,j) ∈ q.blockEdges J := q.block_mem.mpr ⟨q.mem_F.mpr hadj,hu,hv⟩
  exact ⟨hv,q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨he,i,j,rfl,hadj,hcon⟩,
    fun h => hadj.ne (congrArg q.U h)⟩)⟩

theorem allCore_count (hj : J ∈ q.blocks.blocks)
    (hm : q.terminals J ⊆ q.marked J) :
    2*(q.allCore J).card = 2*(J ∩ q.ordinary).card + 3*(q.terminals J).card := by
  have hs : q.allCore J ⊆ q.blockEdges J := filter_subset _ _
  rw [← q.valence_sum hs,← sum_inter_add_sum_sdiff _ q.ordinary,← terminals]
  congr 1
  · refine (sum_congr rfl (g:=fun _ => (2:ℕ)) fun U hu => ?_).trans ?_
    · rw [q.neighbor_valence hs,q.neighbors_allCore hj (mem_inter.mp hu).1]
      exact q.ordinary_degree hj (mem_inter.mp hu).1 (mem_inter.mp hu).2
    simp [mul_comm]
  refine (sum_congr rfl (g:=fun _ => (3:ℕ)) fun U hu => ?_).trans ?_
  · rw [q.neighbor_valence hs,q.neighbors_allCore hj (mem_sdiff.mp hu).1]
    exact (mem_filter.mp (hm hu)).2.2.2.1
  simp [mul_comm]

theorem odd_mark_bound (hj : J ∈ q.blocks.blocks) (ht : (q.terminals J).card % 2 = 1) :
    (q.marked J).card < (q.terminals J).card := by
  by_contra! h
  have he := q.allCore_count hj (eq_of_subset_of_card_le (q.mark_terminal_base J) h).ge
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.odd_mark_bound
