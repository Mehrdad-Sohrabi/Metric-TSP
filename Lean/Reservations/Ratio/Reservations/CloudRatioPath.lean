import Reservations.CloudRatioBlock
import Reservations.CloudCycleAccount
import Reservations.CloudAcyclicPaid
import Reservations.PathAdvanceStarPrice

/-! # The path estimate without any residual price hypothesis -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open Step Route Paths.Search
set_option maxHeartbeats 6600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

theorem off_blocks_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) :
    P.shortfall A G J ≤ P.offCost J := by
  by_contra! bad
  obtain ⟨pos,hj,hh⟩ := P.offCost_gap A G hx bad
  have hb := (mem_filter.mp hj).1
  have gap₀ := lt_of_le_of_lt (le_add_of_nonneg_right (q.cutDeficit_nn hb)) hh
  have gap : q.offCycleExtra J < P.localGap A G J := (le_add_of_nonneg_right (q.cutExtra_nn J)).trans_lt gap₀
  have h := (q.offCycleExtra_nn hx J).trans_lt gap
  have openPrice := P.openPrice_of_pos A G hx hq hs hf hsat hp hj h
  have hr := openPrice.support.shape.focused.rel
  have many := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  have z := P.positive_cycles A G hx hq hs hf hsat hp pos
  have ht : 3 ≤ (q.twoTerminals J).card := by
    rw [twoTerminals,card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _)]
    have nonempty := q.classes_positive hr.2.1 (B.heavy J)
    have bound := q.classes_bound hj (B.basis J hb) (q.relevant_two hr)
    by_contra! few
    exact z.ne' (openPrice.poles ⟨hr,by omega,many⟩)
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hr,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  exact gap₀.not_ge (P.cycle_block_paid A G N hx hq hs hsat ht many z)

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

theorem star_price : StarPriceComparison := by
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    star extra unmarked ends twin flip attachment clipped incidence route busy circuits total fees
    splitLoad splitUnits cuts tickets num ifzero branches tests inner count cont weighted outer large
  refine t.retained_of_off_blocks hc (Fin.last n) unit ht full hb ?_
  intro R J _
  exact (P.search R).off_blocks_paid (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R)

theorem section_six : PathEstimates := pathEstimates_of_star_price star_price

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.section_six
