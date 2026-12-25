import Reservations.PathAdvanceSeriesBound
import Reservations.PathAdvanceSeriesCount

/-! # Discounted chord count in the two ranks of §6 -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace PriceRun
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)

theorem discount_rank (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (b : q.BranchForest (B.heavy J) T J) (zero : q.cycles J = 0)
    (o : q.Orientation (B.heavy J) J) (g : q.Assignments J S)
    {w : ℝ} (hu : 2 ≤ (q.uncounted J w).card) :
    3*((P.discounted J).card:ℤ) ≤ (q.heavyClasses (B.heavy J) J).card +
      ((q.uncountedHeavy J w).card:ℤ) + o.surplus S w + o.rS S w + 2*q.spare (B.heavy J) J := by
  have total := o.terminal_total hx hq b zero w
  have bound := P.discount_clusters hs b.rel zero o w
  have layer := g.layer b.rel.1 b.base o w
  have size := selected_card layer.sub layer.before
  have second := layer.second
  rw [q.selected_count b.rel.1 b.base w] at second
  obtain ⟨image,_,left⟩ := layer.images hu
  have base := q.component_count b.rel.1 b.base
  unfold Orientation.offCore Orientation.terminalCore spare at total
  unfold Orientation.surplus Orientation.rB Orientation.rS spare
  unfold componentRank at second ⊢
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.discount_rank
