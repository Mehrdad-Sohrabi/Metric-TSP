import Reservations.PathAdvanceFlipNet

/-!
# Acyclic blocks without a marked non-isolate have no shortfall

The two weighted cut estimates are both for the original price run.
Their mixed charge pays every attachment without changing the search
tree. Only surplus spent on non-isolate marks can remain outstanding.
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


def flipLimit (J : Finset (Piece n)) : Prop :=
  P.localGap A G J + 0.598*(q.spare (B.heavy J) J:ℝ) +
      0.080*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
    0.0192 + 0.365*(((q.marked J \ q.isolates J).card):ℝ)

theorem flip_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0) :
    P.flipLimit A G J := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  unfold flipLimit
  linarith only [pool,P.trace_ledger A G N hx hq hs hsat,C.mixed_rates zero hx hq,
    C.combined_forest hx hq]

theorem flip_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) (zero : q.cycles J = 0) :
    (q.marked J \ q.isolates J).Nonempty ∧ P.flipLimit A G J := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have positive := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj positive
  have hr := r.prior.shape.support.shape.focused.rel
  have h := P.flip_limit A G hx hq hs hsat hr zero
  refine ⟨card_pos.mp ?_,h⟩
  by_contra! none
  rw [flipLimit,Nat.eq_zero_of_le_zero none,Nat.cast_zero] at h
  have act : 0 < P.offPathUnits A G J := by
    by_contra! empty
    have old := P.offPath_limit A G hx hq hs hf hsat hp J
    rw [Nat.eq_zero_of_le_zero empty,Nat.cast_zero,mul_zero,mul_zero] at old
    exact pos.not_ge old
  have ne := (P.offPath_support A G act).2.1
  have basis := B.basis J (mem_filter.mp hj).1
  have classes := q.classes_positive hr.2.1 (B.heavy J)
  have room := q.classes_bound hr.1 basis (q.relevant_two hr)
  have hm := Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card
  by_cases eq : (q.heavyClasses (B.heavy J) J).card = 1
  · have ha : (1:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) := by
      exact_mod_cast (show 1 ≤ q.spare (B.heavy J) J by unfold spare; omega)
    rw [eq,Nat.cast_one] at h
    linarith only [ha,h,hm,positive]
  have ha : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hr.1 basis (q.relevant_two hr))
  have two : (2:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by
    exact_mod_cast (show 2 ≤ (q.heavyClasses (B.heavy J) J).card by omega)
  linarith only [ha,two,h,hm,positive]

theorem unmarked_acyclic_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (zero : q.cycles J = 0) (marks : q.marked J ⊆ q.isolates J) :
    P.shortfall A G J ≤ 0 := by
  by_contra! pos
  obtain ⟨W,hw⟩ := (P.flip_positive A G hx hq hs hf hsat hp pos zero).1
  exact (mem_sdiff.mp hw).2 (marks (mem_sdiff.mp hw).1)

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def MixedPriceComparison : Prop :=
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



theorem pathEstimates_of_mixed_price (price : MixedPriceComparison) : PathEstimates := by
  apply pathEstimates_of_attachment_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).flip_positive (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_acyclic_paid
#print axioms Reservations.Manuscript.pathEstimates_of_mixed_price
