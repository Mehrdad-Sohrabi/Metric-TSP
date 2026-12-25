import Reservations.PathAdvancePairPaid
import Reservations.PathAdvanceSeriesTest

/-!
# Each additional heavy class requires more unmarked isolates

Combine the equal-rank integral with the lower end payment.
The same calculation for positive cycle rank keeps the end remainder.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def starBound (J : Finset (Piece n)) : Prop :=
  388*q.spare (B.heavy J) J + 356*((q.heavyClasses (B.heavy J) J).card:ℤ) +
    151*(q.isolates J ∩ q.marked J).card <
      484 + 49*((q.isolates J \ q.marked J).card:ℤ) + 418*q.cycles J +
        117*(P.discounted J).card + endExcess (q.cycles J) (q.marked J \ q.isolates J).card

def starTest (J : Finset (Piece n)) : Prop :=
  (2 ≤ (q.isolates J \ q.marked J).card → P.starBound J) ∧
  (q.cycles J = 0 → 3 ≤ (q.isolates J \ q.marked J).card ∧ P.endAccount J ∧
    (P.discounted J).Nonempty ∧ q.cutDeficit J < 0.117*((P.discounted J).card:ℝ) ∧
    P.seriesTest J ∧
    388*q.spare (B.heavy J) J + 239*((q.heavyClasses (B.heavy J) J).card:ℤ) +
      151*(q.isolates J ∩ q.marked J).card <
        367 + 49*((q.isolates J \ q.marked J).card:ℤ))

theorem star_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J)
    (pos : 0 < P.localGap A G J) (many : 2 ≤ (q.isolates J \ q.marked J).card) :
    P.starBound J := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have ledger := P.discount_ledger A G N hx hq hs hsat
  have used := mul_nonneg tariff_values.2.1 (N.free_nn hx)
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have paid := equal_stars hx hq hj b.base (B.best J hb) many p hp
    (show q.isolates J \ q.marked J ⊆ q.isolates J \ q.marked J from Subset.rfl)
    (empty_setting b.base) (by
      rintro _ _ ⟨i,j,_,_,adj⟩
      exact (notMem_empty _ (edgeGraph_adj.mp adj).1).elim)
    (fun _ h _ => by
      rw [union_empty]
      exact q.isolate_no_heavy hj.1 b.base (mem_sdiff.mp h).1)
  rw [sum_empty,add_zero] at paid
  unfold BlockTrees.completionCap at ledger
  unfold starBound
  apply (Int.cast_lt (R:=ℝ)).mp
  push_cast
  linarith only [pos,ledger,paid,used,N.capped_rates hx hq p top,q.capped_total J p,leaf_total hx hq hj,
    end_payment_net hx hq hj,q.end_remainder_int J]

theorem star_test (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) : P.starTest J := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have hb := (mem_filter.mp hj).1
  have h := (q.cutDeficit_nn hb).trans_lt price
  have hr := (P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h).prior.shape.support.shape.focused.rel
  have bound := P.star_bound A G hx hq hs hsat hr h
  refine ⟨bound,fun zero => ?_⟩
  have many := (P.extra_test A G hx hq hs hf hsat hp pos).2 zero
  have lim := bound many
  rw [starBound,zero,endExcess,ite_eq_left rfl] at lim
  have classes := (P.twin_restriction A G hx hq hs hf hsat hp pos zero).1
  have saved := P.discount_count hs hj hr.2.1
  have spare := q.spare_nn hj (B.basis J hb) (q.relevant_two hr)
  have gap := P.acyclic_gap A G hx hq hs hsat hr zero many (by omega)
  have affected : (P.discounted J).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero,mul_zero] at gap
    exact h.not_ge gap
  have series := P.series_test A G hx hq hs hsat hr zero many (by omega) h
  refine ⟨?_,P.end_account A G hx hq hs hsat hr zero many h,affected,price.trans_le gap,series,?_⟩ <;> omega

theorem undiscounted_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (zero : q.cycles J = 0) (none : (P.discounted J).card = 0) :
    P.shortfall A G J ≤ 0 := by
  by_contra! pos
  have affected := ((P.star_test A G hx hq hs hf hsat hp pos).2 zero).2.2.1
  exact (card_pos.mpr affected).ne' none

theorem two_unmarked_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (zero : q.cycles J = 0) (few : (q.isolates J \ q.marked J).card ≤ 2) :
    P.shortfall A G J ≤ 0 := by
  by_contra! pos
  have := (P.star_test A G hx hq hs hf hsat hp pos).2 zero
  omega

end PriceRun
end Reservations.Bands.Region.Schedule

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def StarPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 88 < n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    ∀ K : Labels (n+1), IsKruskal (-c) K →
    L.rootReserve hc (Fin.last n) < 0.086 * (∑ e ∈ K, Grid.basePrice D.u (c e)) →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) →
      P.guaranteedPrice hc (Fin.last n) K W < (∑ e ∈ K, c e) + lpCost c x / 2 →
      ∀ (a : Played P W) (t : a.Tracking),
      t.BidStrategy →
      (Column.v:ℝ)*L.rootReserve hc (Fin.last n) + P.rankCredit < a.shortfallTotal →
      a.signedReserve K hc (Fin.last n) < a.shortfallTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).starTest J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).extraTest J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (L.localPlan R).cycles J = 0 → ((L.localPlan R).isolates J \ (L.localPlan R).marked J).Nonempty) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).endRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (L.localPlan R).cycles J = 0 →
        (P.search R).twinRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (L.localPlan R).cycles J = 0 →
        ((L.localPlan R).marked J \ (L.localPlan R).isolates J).Nonempty ∧
        (P.search R).flipLimit (a.dirs R) (a.pairs.earlier R) J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).attachmentRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).clippedRestriction (a.dirs R) (a.pairs.earlier R) J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).incidenceRestriction (a.dirs R) (a.pairs.earlier R) J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).routeRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).busyTest J ∧ (P.search R).fanTest J) →
      7.507 < a.circuitLoad →
      150140 < a.circuitUnitsTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        0 < (P.search R).circuitCount (a.dirs R) (a.pairs.earlier R) J) →
      7.507 < a.splitLoad →
      30028 < a.splitUnitsTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        0 < (P.search R).cutCount (a.dirs R) (a.pairs.earlier R) J) →
      7.507 < a.ticketLoad →
      7507 < 53*a.offPathCount + 418*a.cycleCountTotal →
      (a.cycleCountTotal = 0 → 142 ≤ a.offPathCount) →
      7.507 < a.branchLoad →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).branchTest J) →
      7.507 < a.innerLoad →
      36 ≤ a.hardInnerCount →
      18 ≤ a.hardContactCount →
      7.507 < a.outerLoad →
      26 ≤ a.offPathCount →
      7.507 < a.uncoveredLoad →
        a.afterBridges ≤ t.retainedReserve K hc (Fin.last n)



theorem pathEstimates_of_star_price (price : StarPriceComparison) : PathEstimates := by
  apply pathEstimates_of_extra_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    extra unmarked ends twin flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ extra unmarked ends twin flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).star_test (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.undiscounted_paid
#print axioms Reservations.Bands.Region.Schedule.PriceRun.two_unmarked_paid
#print axioms Reservations.Manuscript.pathEstimates_of_star_price
