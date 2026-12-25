import Reservations.CloudKruskalCost
import Reservations.CloudKruskalCharge

/-! # Losses released simultaneously by a transferred basis -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

namespace HeavyDirections.Transfer
variable {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T} (g : D.Transfer E)
include g

theorem freed_ends (L : q.RimSelection J T) (hx : x ∈ subtourLP n)
    (hj : q.relevant J) (h : q.First H J) (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e) + (∑ e ∈ L.E, L.activeMiddle e) ≤
      ∑ U ∈ (q.circuit J).interior, (q.loss U - E.charged U) := by
  refine L.freed_losses hj E.charged
    (fun _ hu => E.charged_le_loss hx hj.1 ((q.circuit J).in_subset hu)) ?_ ?_
  · intro A _ inside U hu hp
    exact (g.charged_rim hx hj h t hk (inside hu) hu hp).1
  exact fun _ ha inside paid => g.dropped_end L hx hj h t hk ha inside paid

end HeavyDirections.Transfer
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Transfer.freed_ends
