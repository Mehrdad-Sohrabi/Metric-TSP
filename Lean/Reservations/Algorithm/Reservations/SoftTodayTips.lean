import Reservations.SoftTodayEnds
import Reservations.PathDenseCount

/-!
# End tests in the actual failed-edge count
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H : Labels q.final.card}

theorem terminal_successes_with_exceptions (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card) :
    (H \ q.trialEdges H J).card + 2 ≤
      (q.denseEdges H H J).card + (q.terminals J \ q.marked J).card := by
  have h := two_end_tests hj hh ht hn
  have eq : q.denseEdges H H J =
      (H \ q.trialEdges H J) ∪ ((H \ q.insideLinks J) ∩ q.trialEdges H J) := by
    ext e
    simp only [denseEdges,mem_filter,mem_union,mem_sdiff,mem_inter]
    tauto
  have hd : Disjoint (H \ q.trialEdges H J) ((H \ q.insideLinks J) ∩ q.trialEdges H J) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  rw [eq,card_union_of_disjoint hd]
  omega

theorem terminal_successes (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J)) (hm : q.terminals J ⊆ q.marked J)
    (hn : 2 ≤ (q.terminals J).card) :
    (H \ q.trialEdges H J).card + 2 ≤ (q.denseEdges H H J).card := by
  have h := terminal_successes_with_exceptions hj hh ht hn
  rwa [sdiff_eq_empty_iff_subset.mpr hm,card_empty,add_zero] at h

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.terminal_successes
