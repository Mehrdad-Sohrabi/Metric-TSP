import Reservations.PathAdvanceSeriesLayer

/-! # The small images forced by a tight rank layer -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace Orientation
variable (o : q.Orientation H J)

theorem tight_image (g : q.Assignments J S) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) {w : ℝ} (hu : 2 ≤ (q.uncounted J w).card)
    (tight : o.surplus S w = 0) {K : Finset (Piece n)}
    (hk : K ∈ Residual.selected (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w)) :
    smallImage (q.indexed (H ∪ o.edges w)) (q.indexed (H ∪ S)) (q.indexed (H ∪ S ∪ o.edges w))
      J (q.uncounted J w) K := by
  have layer := g.layer hj hh o w
  have total := layer.sum_weight
  rw [q.selected_count hj hh w,q.split_ordinary hj hh w] at total
  have low := single_le_sum (s:=Residual.selected (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w))
    (f:=Residual.weight (q.indexed (H ∪ o.edges w)) (q.indexed (H ∪ S))
      (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w))
    (fun _ h => by have := layer.local_weight hu h; omega) hk
  rw [total] at low
  unfold surplus rB rS at tight
  rcases layer.local_weight hu hk with big|⟨_,small⟩
  · omega
  exact small

theorem tight_count (g : q.Assignments J S) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) {w : ℝ} (hu : 2 ≤ (q.uncounted J w).card)
    (tight : o.surplus S w = 0) :
    ((Residual.selected (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w)).card:ℤ) =
      (q.heavyClasses H J).card + ((q.countedIsolates J w).card:ℤ) - o.rS S w := by
  have layer := g.layer hj hh o w
  have first := layer.first
  have second := layer.second
  rw [q.selected_count hj hh w,q.split_ordinary hj hh w] at first
  rw [q.selected_count hj hh w] at second
  obtain ⟨hi,he,hl⟩ := layer.images hu
  unfold surplus rB rS at tight
  unfold rS
  omega

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.tight_image
#print axioms Reservations.Bands.Region.Schedule.Orientation.tight_count
