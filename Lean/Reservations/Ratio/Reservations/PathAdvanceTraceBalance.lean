import Reservations.PathAdvanceTraceMarks
import Reservations.PathAdvanceRouteSpread

/-!
# Trace obstruction in the price comparison

In acyclic blocks either a non-isolate mark absorbs the actual
gap and the structural margin or there is a specific failure of
the clipped isolate comparison. For each assignment we identify
the responsible isolate and the only possible source patterns.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)


def traceRestriction (J : Finset (Piece n)) : Prop :=
  ∀ N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J, q.cycles J = 0 →
    (0 < P.localGap A G J + P.traceRoom J ∨ (q.marked J \ q.isolates J).card = 0) →
      ∃ W ∈ q.isolates J, N.unmetPlus W ∧
        ((∃ U, N.Pressed U W) ∨ 4 ≤ (N.traceSenders W).card ∨
          ((N.traceSenders W).card = 3 ∧ ∃ U ∈ N.traceDoubles,
            W ∈ q.pendantSet (B.heavy J) (q.portion P.tree J) J U))

theorem trace_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (pos : 0 < P.shortfall A G J) :
    P.traceRestriction A G J := by
  intro N zero cost
  apply P.trace_obstruction A G N zero hx hq hs hsat
  rcases cost with cost | no
  · exact cost
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have paid := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have spare : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj N.path.base (q.relevant_two N.path.rel))
  have classes : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast q.classes_positive N.path.rel.2.1 (B.heavy J)
  rw [traceRoom,no,Nat.cast_zero]
  linarith only [spare,classes,paid,Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card]

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def TracePriceComparison : Prop :=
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
        (P.search R).traceRestriction (a.dirs R) (a.pairs.earlier R) J) →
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



theorem pathEstimates_of_trace_price (price : TracePriceComparison) : PathEstimates := by
  apply pathEstimates_of_incidence_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).trace_positive (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
    (hb.saturated R) pos

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_trace_price
