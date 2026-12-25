import Reservations.PathAdvanceSeriesPrice
import Reservations.PathAdvanceSeriesImages

/-! # Any acyclic shortfall yields at most three small images with no spare terminal -/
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
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def seriesTest (J : Finset (Piece n)) : Prop :=
  q.spare (B.heavy J) J = 0 ∧ (q.heavyClasses (B.heavy J) J).card ≤ 9 ∧
  ∃ (S : Labels q.final.card) (_ : q.Assignments J S)
    (o : q.Orientation (B.heavy J) J) (w : ℝ),
    let M := q.indexed (B.heavy J ∪ S ∪ o.edges w)
    let U := q.uncounted J w
    o.risk S (P.discounted J).card w ∧ o.surplus S w = 0 ∧
    (q.countedIsolates J w).card ≤ 1 ∧ (q.uncountedHeavy J w).card ≤ 3 ∧
    (Residual.selected M J U).card ≤ 3 ∧
    ∀ K ∈ Residual.selected M J U, smallImage (q.indexed (B.heavy J ∪ o.edges w))
      (q.indexed (B.heavy J ∪ S)) M J U K

theorem series_test (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card)
    (pos : 0 < P.localGap A G J) : P.seriesTest J := by
  obtain ⟨S,g,o,w,bad⟩ := P.risk_layer A G hx hq hs hsat hj zero hk pos
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨ae,ke,tight,me,je,rank⟩ := P.risk_restriction hx hq hs b zero many hk o g bad
  have hu : 2 ≤ (q.uncounted J w).card := by
    refine many.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have count := o.tight_count g hj.1 b.base hu tight
  exact ⟨ae,ke,S,g,o,w,bad,tight,me,je,by omega,fun _ h => o.tight_image g hj.1 b.base hu tight h⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.series_test
