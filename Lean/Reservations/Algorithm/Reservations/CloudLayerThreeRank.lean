import Reservations.CloudLayerThreeBase
import Reservations.CloudKruskalBasis
import Reservations.PathTodayActiveStrings
import Reservations.CloudDensityPeak

/-! # Active rank counts intact circuit strings

The active representatives correspond to the disjoint union of all
skipped strings and the live strings of the chosen basis. The skipped
count cancels against the cycle rank. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.RimSelection
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)}
  {H T : Labels q.final.card} {e : Label q.final.card} (L : q.RimSelection J T)

private theorem meets (ha : A ∈ q.strings J)
    (he : e ∈ q.stringEdges J A) (hit : e ∈ (q.circuit J).pool) :
    (A ∩ (q.circuit J).interior).Nonempty := by
  obtain ⟨_,i,hi,hu⟩ := mem_filter.mp he
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi
  have hv := (q.vertices_of_adj (q.circuit J).in_block
    (q.adj_of_mem (q.circuit J).in_region hit)).1
  exact ⟨q.U i,mem_inter.mpr ⟨hu,mem_inter.mpr ⟨hv,(mem_inter.mp (component_sub ha hu)).2⟩⟩⟩

theorem active_card (hj : q.relevant J) (h : q.First H J) :
    L.active.card = ((q.circuit J).liveStrings H).card + q.cycles J := by
  let C := q.circuit J
  let X := (q.strings J).filter fun A => (A ∩ C.interior).Nonempty
  have active_eq : L.active = X.image L.pick := by
    refine Subset.antisymm ?_ ?_
    · intro e he
      obtain ⟨hit,hp⟩ := mem_inter.mp he
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hit
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,meets ha (mem_sdiff.mp (L.mem A ha)).1 hp⟩)
    intro e he
    obtain ⟨A,ha,rfl⟩ := mem_image.mp he
    obtain ⟨ha,U,hu⟩ := mem_filter.mp ha
    exact mem_inter.mpr ⟨L.pick_mem ha,L.pick_active (C:=q.fullCut J) hj ha
      (mem_inter.mp hu).1 (mem_inter.mp hu).2⟩
  have skipped : q.skippedStrings H J ⊆ X := by
    intro A ha
    obtain ⟨ha,miss⟩ := mem_filter.mp ha
    obtain ⟨e,he,hn⟩ := not_subset.mp miss
    have hit : e ∈ C.pool \ H := by
      rw [(C.restriction hj h.1).2]
      exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,hn⟩
    exact mem_filter.mpr ⟨ha,meets ha he (mem_sdiff.mp hit).1⟩
  have diff : X \ q.skippedStrings H J = C.liveStrings H := by
    ext A
    simp only [X,CycleSet.liveStrings,unbroken,mem_sdiff,mem_filter]
    tauto
  have size := card_sdiff_add_card_eq_card skipped
  rw [diff,q.skipped_eq_omitted hj.1 h.1,poolOmitted,card_sdiff_of_subset h.1.sub] at size
  have inj : Set.InjOn L.pick (↑X : Set (Finset (Piece n))) :=
    (L.pick_inj hj).mono (show X ⊆ q.strings J from filter_subset _ _)
  rw [active_eq,card_image_of_injOn inj]
  have := q.cycles_eq hj h.1
  unfold C at size
  omega

theorem active_rank (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    rank L.base L.active = (((q.circuit J).liveStrings H).card:ℝ) := by
  have eq := L.active_eq hj (L.base_acyclic hj h t hk)
  rw [L.active_card hj h,Nat.cast_add] at eq
  linarith only [eq]

end Reservations.Bands.Region.Schedule.RimSelection
#print axioms Reservations.Bands.Region.Schedule.RimSelection.active_rank
