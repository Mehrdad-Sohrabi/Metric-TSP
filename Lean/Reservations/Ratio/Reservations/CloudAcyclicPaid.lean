import Reservations.CloudAcyclicLocal
import Reservations.PathAdvanceStarPrice

/-! # The acyclic case of the path comparison

The strengthened component inequality applies at every potentially
violating layer. The resulting three integer profiles admit an
integrated price on one fixed star assignment. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open Step Residual Route Paths.Search
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {Seed : q.PriceSeed} (P : PriceRun Seed B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem acyclic_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : Seed.Ordinary)
    (hf : A.funded Seed.book) (hsat : A.Saturated) (hp : A.Parallel)
    (zero : q.cycles J = 0) : P.shortfall A G J ≤ 0 := by
  by_contra! pos
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have hb := (mem_filter.mp hj).1
  have h := (q.cutDeficit_nn hb).trans_lt price
  have hr := (P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h).prior.shape.support.shape.focused.rel
  have many := ((P.star_test A G hx hq hs hf hsat hp pos).2 zero).1
  have classes := (P.twin_restriction A G hx hq hs hf hsat hp pos zero).1
  have hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card := by omega
  exact h.not_ge (P.acyclic_local_gap A G hx hq hs hsat hr zero many hk)

theorem positive_cycles (hx : x ∈ subtourLP n) (hq : q.Full) (hs : Seed.Ordinary)
    (hf : A.funded Seed.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) : 0 < q.cycles J :=
  Nat.pos_of_ne_zero fun zero => pos.not_ge (P.acyclic_paid A G hx hq hs hf hsat hp zero)

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.acyclic_paid
#print axioms Reservations.Bands.Region.Schedule.PriceRun.positive_cycles
