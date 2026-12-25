import Reservations.PathAdvanceCuts

/-!
# Deducting the largest simultaneous deficits from the covering bill

Inactive blocks retain their original bill. Active blocks use the
actual completion cost, so every unit of their partial-cut deficit
is free on the tree side of the ledger.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 3400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J : Finset (Piece n)}

def activeCut (q : Schedule R R.children) :=
  ∑ J ∈ q.cyclic, if q.active J then q.cutDeficit J else 0

theorem activeCut_ge (q : Schedule R R.children) (hx : x ∈ subtourLP n) :
    q.activeDeficit ≤ q.activeCut := by
  refine sum_le_sum fun J hj => ?_
  by_cases h : q.active J
  · rw [ite_eq_left h,ite_eq_left h]
    exact q.deficiency_le_cut hx (mem_filter.mp hj).1
  rw [ite_eq_right h,ite_eq_right h]

namespace BlockTrees
variable (B : BlockTrees q)

theorem coverAt_cut (hx : x ∈ subtourLP n) : q.activeCut ≤ B.coverAt := by
  have h : (∑ J ∈ q.blocks.blocks, B.loss J) + q.activeCut ≤
      (∑ J ∈ q.blocks.blocks, q.cutDeficit J) +
      (∑ J ∈ q.blocks.blocks, B.prescribedLoss J) + B.completionBill := by
    rw [activeCut,completionBill,cyclic,sum_filter,sum_filter,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun J hj => ?_
    split
    next hc =>
      have hc' : J ∈ q.cyclic := mem_filter.mpr ⟨hj,hc⟩
      rw [B.loss_split hj]
      by_cases ha : q.active J
      · rw [ite_eq_left ha,netCompletion,ite_eq_left ha,← B.completion_exact]
        exact le_of_eq (by ring)
      rw [ite_eq_right ha]
      linarith only [B.completion_point hx hc',q.deficiency_le_cut hx hj]
    next hn =>
      have h' := (B.basis J hj).sub
      rw [q.without_ordinary hj (fun h => hn (mem_filter.mp h).2),subset_empty] at h'
      rw [prescribedLoss,h',sum_empty,add_zero,add_zero,add_zero]
      exact (B.bridge_loss hx hj hn).trans (q.deficiency_le_cut hx hj)
  rw [coverAt,cappedLoss,all,sum_biUnion B.disjoint,B.fixed_sum,attachmentCount]
  unfold loss at h
  linarith only [h,q.cutDeficit_budget hx]

end BlockTrees
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BlockTrees.coverAt_cut
