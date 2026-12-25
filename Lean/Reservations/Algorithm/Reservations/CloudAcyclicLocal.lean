import Reservations.CloudAcyclicDiscount
import Reservations.CloudLayerPaid

/-! # A direct acyclic price bound

With at least three unmarked isolates and two heavy components,
the discount estimate covers every layer on a common assignment.
No funding or parallelism assumptions on the directions are needed
for this local comparison. -/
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

theorem acyclic_local_gap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : Seed.Ordinary)
    (hsat : A.Saturated) (hr : q.relevant J) (zero : q.cycles J = 0)
    (many : 3 ≤ (q.isolates J \ q.marked J).card)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card) :
    P.localGap A G J ≤ 0 := by
  have hb := (mem_filter.mp hr.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hr,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  exact P.paid_across_layers A G hx hq hs hsat hr zero many hk
    (P.strong_discount hx hq hs b zero many hk)

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.acyclic_local_gap
