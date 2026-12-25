import Reservations.CloudDensityActive

/-! # Exact accounting on the cycle interior

The active strings form a disjoint partition of the interior. In particular
each middle loss may be charged independently of the two end losses.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

namespace RimSelection
variable (L : q.RimSelection J T)

private def support (q : Schedule R R.children) (J : Finset (Piece n)) : q.CutPool J :=
  let C := q.circuit J
  ⟨C.pool,C.tree,C.basis,C.enabled,C.sub,C.solid⟩

theorem active_string (hj : q.relevant J) (he : e ∈ L.E) (hc : e ∈ (q.circuit J).pool) :
    L.string e ⊆ (q.circuit J).interior := by
  have ha := L.string_mem hj he
  have rim := L.mem _ ha
  rw [L.pick_string hj he] at rim
  obtain ⟨i,j,eq,hend⟩ := q.rim_orientation hj.1 ha rim
  have hU := (directed_mem.mp hend).1
  rw [eq] at hc
  exact (support q J).whole_string ha hU (mem_inter.mpr
    ⟨(q.vertices_of_adj (q.circuit J).in_block (q.adj_of_mem (q.circuit J).in_region hc)).1,
      (mem_inter.mp (component_sub ha hU)).2⟩)

theorem active_partition (hj : q.relevant J) :
    (L.E ∩ (q.circuit J).pool).biUnion L.string = (q.circuit J).interior := by
  refine Subset.antisymm ?_ (L.interior_selected (C:=support q J) hj ?_)
  · intro U hu
    obtain ⟨e,he,hu⟩ := mem_biUnion.mp hu
    exact L.active_string hj (mem_inter.mp he).1 (mem_inter.mp he).2 hu
  intro e he
  by_cases h : e ∈ L.E
  · exact mem_union_right _ (mem_inter.mpr ⟨h,he⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨(support q J).sub he,h⟩)

theorem active_sum (hj : q.relevant J) (f : Piece n → ℝ) :
    (∑ e ∈ L.E ∩ (q.circuit J).pool, ∑ U ∈ L.string e, f U) =
      ∑ U ∈ (q.circuit J).interior, f U := by
  rw [← sum_biUnion (L.string_disjoint hj inter_subset_left),L.active_partition hj]

theorem end_sub (q : Schedule R R.children) (J A : Finset (Piece n)) :
    q.stringOrdEnds J A ⊆ A := by
  intro U hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact (directed_mem.mp hp).1

theorem active_losses (hj : q.relevant J) :
    (∑ e ∈ L.E, L.activeX e) + (∑ e ∈ L.E, L.activeMiddle e) =
      ∑ U ∈ (q.circuit J).interior, q.loss U := by
  unfold activeX activeMiddle
  rw [sum_ite_mem,sum_ite_mem,← sum_add_distrib,← L.active_sum hj]
  refine sum_congr rfl fun e _ => ?_
  rw [add_comm]
  exact sum_sdiff (end_sub q J (L.string e))

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.active_losses
