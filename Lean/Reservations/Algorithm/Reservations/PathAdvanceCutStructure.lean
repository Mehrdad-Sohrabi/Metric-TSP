import Reservations.PathAdvanceBranchCut
import Reservations.PathAdvanceCutRows

/-!
# Counting the low-degree cuts among isolates

In the terminal graph a split isolate has at least two neighbors.
If there are exactly two then the cut is unmarked. Every other cut
uses the extra unit of the block decomposition estimate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def lowCuts (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.splitIsolates J).filter fun W => ((q.terminals J).filter (R.graph.Adj W)).card ≤ 2

theorem lowCuts_sub : q.lowCuts J ⊆ q.isolates J \ q.marked J := by
  intro W hw
  obtain ⟨hs,low⟩ := mem_filter.mp hw
  have wi := (mem_filter.mp hs).1
  refine mem_sdiff.mpr ⟨wi,?_⟩
  intro hm
  have tr := (mem_filter.mp hm).2.2.2.1
  have sub : usable R.graph J W ⊆ (q.terminals J).filter (R.graph.Adj W) := by
    intro V hv
    obtain ⟨hvj,hv'⟩ := mem_usable.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvj,disjoint_left.mp (mem_filter.mp wi).2 hv⟩,hv'.1⟩
  have := card_le_card sub
  omega

theorem lowCuts_exact (hw : W ∈ q.lowCuts J) :
    ((q.terminals J).filter (R.graph.Adj W)).card = 2 := by
  obtain ⟨hs,low⟩ := mem_filter.mp hw
  obtain ⟨_,P,hp,wp,L,hl,wl,sep⟩ := mem_filter.mp hs
  by_contra ne
  have he := card_le_one.mp (show ((q.terminals J).filter (R.graph.Adj W)).card ≤ 1 by omega)
    _ (mem_filter.mpr ⟨hp,wp⟩) _ (mem_filter.mpr ⟨hl,wl⟩)
  subst L
  exact sep (.refl P)

theorem split_limit (ne : (q.splitIsolates J).Nonempty) :
    4*(q.splitIsolates J).card + 6 ≤ 3*(q.terminals J).card + (q.lowCuts J).card := by
  obtain ⟨D⟩ := Residual.decompose R.graph (q.terminals J)
  have sub : q.splitIsolates J ⊆ q.terminals J :=
    (show q.splitIsolates J ⊆ q.isolates J from filter_subset _ _).trans (filter_subset _ _)
  have h := D.high_cuts sub ne
    (show q.splitIsolates J \ q.lowCuts J ⊆ q.splitIsolates J from sdiff_subset)
    (fun _ hw => D.rows_cut (sub hw) (mem_filter.mp hw).2) (by
      intro W hw
      obtain ⟨hs,no⟩ := mem_sdiff.mp hw
      by_contra! low
      exact no (mem_filter.mpr ⟨hs,by omega⟩))
  have := card_sdiff_add_card_eq_card (show q.lowCuts J ⊆ q.splitIsolates J from filter_subset _ _)
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.split_limit
