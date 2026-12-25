import Reservations.PathAdvanceEndCycles

/-!
# Remaining end-payment comparison on played blocks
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

def endRestriction (J : Finset (Piece n)) : Prop :=
  P.endTest J ∧ P.highCycleTest J ∧ endCases (q.terminals J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.marked J).card
    (q.isolates J \ q.marked J).card (q.cycles J) (P.discounted J).card (q.spare (B.heavy J) J)

theorem end_restriction (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) :
    P.endRestriction J := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have h := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have many := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  have basis := B.basis J (mem_filter.mp hj).1
  have bounds := P.end_test A G hx hq hs hsat hr many h
  have count := card_sdiff_add_card_inter (q.marked J) (q.isolates J)
  rw [inter_comm] at count
  have non := card_le_card (sdiff_subset_sdiff (q.mark_terminal_base J)
    (show q.isolates J ⊆ q.isolates J from Subset.rfl))
  rw [card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _)] at non
  have ht := q.classes_bound hj basis (q.relevant_two hr)
  have two (zero : q.cycles J = 0) : 2 ≤ (q.heavyClasses (B.heavy J) J).card := by
    exact_mod_cast (P.twin_restriction A G hx hq hs hf hsat hp pos zero).1
  exact ⟨bounds,P.high_cycle_test A G hx hq hs hsat hr many h,
    end_cases_arith (q.classes_positive hr.2.1 (B.heavy J)) many
    (q.spare_nn hj basis (q.relevant_two hr)) rfl (card_le_card (q.mark_terminal_base J)) count
    (card_sdiff_add_card_inter (q.isolates J) (q.marked J)) (by omega)
    (P.discount_count hs hj hr.2.1) (q.odd_mark_bound (mem_filter.mp hj).1) two bounds⟩

theorem marked_isolates_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (zero : q.cycles J = 0) (covered : q.isolates J ⊆ q.marked J)
    (outside : (q.marked J).card ≠ (q.terminals J).card ∨
      (q.heavyClasses (B.heavy J) J).card ≠ 2 ∨ (q.isolates J).card ≠ 6 ∨
      (P.discounted J).card ≠ 1) :
    P.shortfall A G J ≤ 0 := by
  by_contra! pos
  have limits := (P.end_restriction A G hx hq hs hf hsat hp pos).2.2.1 zero
  have empty : (q.isolates J \ q.marked J).card = 0 :=
    card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr covered)
  have shape := (limits (by omega)).2.2.2.2 empty
  rcases outside with miss|miss|miss|miss <;> omega

end PriceRun
end Reservations.Bands.Region.Schedule

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def EndPriceComparison : Prop :=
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



theorem pathEstimates_of_end_price (price : EndPriceComparison) : PathEstimates := by
  apply pathEstimates_of_twin_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    twin flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ twin flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).end_restriction (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.marked_isolates_paid
#print axioms Reservations.Manuscript.pathEstimates_of_end_price
