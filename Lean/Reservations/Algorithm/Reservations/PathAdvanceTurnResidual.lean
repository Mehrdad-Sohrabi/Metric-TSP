import Reservations.PathAdvanceTurnStraight
import Reservations.PathAdvanceBalance

/-!
# After paying all single-string blocks

The only remaining positive shortfalls are outside the single-string
case, with at least five failures if marked or eight if unmarked.
At least 26 isolates across such blocks are necessary even before
the regional rank and unused cover credits are taken into account.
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

def offPathUnits (J : Finset (Piece n)) : ℕ :=
  if 0 < P.shortfall A G J ∧ (q.terminals J).card ≠ (q.isolates J).card + 2 then
    P.outsideUnits A G J
  else 0

theorem offPath_support (h : 0 < P.offPathUnits A G J) :
    0 < P.shortfall A G J ∧ (q.terminals J).card ≠ (q.isolates J).card + 2 ∧
      5 ≤ P.failures J ∧ ((q.marked J).card = 0 → 8 ≤ P.failures J) := by
  rw [offPathUnits] at h
  split at h
  next ok =>
    rw [outsideUnits] at h
    split at h
    next yes =>
      obtain ⟨_,_,test,branch⟩ := yes.1
      refine ⟨ok.1,ok.2,?_,?_⟩
      · by_contra! small
        exact ok.2 (test.2.2 (by omega)).1.g.size
      intro hm
      exact (branch.resolve_left (by omega)).2
    exact (lt_irrefl _ h).elim
  exact (lt_irrefl _ h).elim

theorem offPath_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (J : Finset (Piece n)) :
    P.shortfall A G J ≤ R.price*(Column.v:ℝ)*(0.300*(P.offPathUnits A G J:ℝ)) := by
  have ho : 0 ≤ 0.300*(P.offPathUnits A G J:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have pr := mul_nonneg (show 0 ≤ R.price from (d.positive _).le) v_pos.le
  rcases le_or_gt (P.shortfall A G J) 0 with small|pos
  · exact small.trans (mul_nonneg pr ho)
  obtain ⟨hj,active,price,_⟩ := P.shortfall_support A G hx pos
  have h : 0 < P.localGap A G J := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have init : P.shortfall A G J ≤ R.price*(Column.v:ℝ)*P.localGap A G J := by
    refine (sub_le_self _ (P.extraBid_nn A G J _)).trans ?_
    rw [requested,ite_eq_left (And.intro hj active)]
    exact (sub_le_self _ (mul_nonneg (d.positive R.level).le
      (add_nonneg (P.rebateAt_nn hx J) (P.softMargin_nn A G J)))).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (q.cutDeficit_nn (mem_filter.mp hj).1)) pr)
  have ne : (q.terminals J).card ≠ (q.isolates J).card + 2 := by
    intro ht
    have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
    have hr := r.prior.shape.support.shape.focused.rel
    have g : q.TwoPoles J := ⟨hr,ht,P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h⟩
    have mem := (mem_filter.mp hj).1
    have b : q.Straight (B.heavy J) (q.portion P.tree J) J :=
      ⟨g,by rw [g.rank,r.prior.shape.poles g],B.basis J mem,
        q.portion_forest A.tree mem,B.fixed_on A.extendsFixed mem⟩
    exact price.not_ge (P.straight_marked_paid A G hx hq hs hf hsat hp b)
  have hb := P.bounded_of_pos A G hx hq hs hf hsat hp hj h
  have h₅ := P.five_of_positive A G hx hq hs hf hsat hp hj h
  have test := P.failures_of_positive A G hx hq hs hf hsat hp hj h
  have outside : P.outsideSupport A G J := by
    refine ⟨hb,h₅,test,?_⟩
    by_cases hm : 0 < (q.marked J).card
    · exact .inl hm
    refine .inr ⟨ne,?_⟩
    by_contra! small
    exact ne (hb.1.short (by omega) (by omega)).1.g.size
  rw [offPathUnits,ite_eq_left (And.intro pos ne)]
  refine init.trans (mul_le_mul_of_nonneg_left ?_ pr)
  have lim := P.outside_cap A G hx hq hs hf hsat hp hj
  rwa [outsideGap,ite_eq_left outside] at lim

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def offPathCountAt (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).offPathUnits (a.dirs R) (a.pairs.earlier R) J

def offPathCount := ∑ R, a.offPathCountAt R

def outerLoadAt (R) := max 0
  (0.300*(a.offPathCountAt R:ℝ) -
    ((P.search R).rankSaving/(Column.v:ℝ) +
      ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)))

def outerLoad := ∑ R, a.outerLoadAt R

theorem outerLoad_le :
    a.outerLoad ≤ 0.300*(a.offPathCount:ℝ) := by
  rw [outerLoad,offPathCount,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun R _ => max_le ?_ (sub_le_self _ (add_nonneg (div_nonneg
    ((P.search R).rankSaving_nn hx) v_pos.le) (sub_nonneg.mpr ((P.bases.optimized R).coverAt_cut hx))))
  exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)

namespace Tracking
variable {a} (t : a.Tracking)

theorem shortfall_outside (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    a.shortfallTotal ≤
      (Column.v:ℝ)*(a.outerLoad*Schedules.priceCeiling hc d r) + P.rankCredit +
        (Column.v:ℝ)*(P.coverCredit-a.usedCover) := by
  rw [shortfallTotal,outerLoad,sum_mul,mul_sum,rankCredit,P.coverCredit_eq,usedCover,
    ← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have pr : 0 ≤ R.price := (d.positive _).le
  let Q := P.search R
  let D := a.dirs R
  let G := a.pairs.earlier R
  have init : (∑ J ∈ (L.localPlan R).blocks.blocks, Q.shortfall D G J) ≤
      (∑ J ∈ (L.localPlan R).cyclic, Q.shortfall D G J) := by
    rw [← sum_sdiff (show (L.localPlan R).cyclic ⊆ (L.localPlan R).blocks.blocks from filter_subset _ _)]
    apply add_le_of_nonpos_left
    exact sum_nonpos fun J hj => le_of_not_gt fun pos =>
      (mem_sdiff.mp hj).2 (Q.shortfall_support D G hx pos).1
  refine init.trans (le_trans (sum_le_sum fun J _ =>
    Q.offPath_limit D G hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
      (h.parallel R) J) ?_)
  rw [← mul_sum]
  have total : (∑ J ∈ (L.localPlan R).cyclic, (0.300*(Q.offPathUnits D G J:ℝ))) =
      0.300*(a.offPathCountAt R:ℝ) := by
    rw [offPathCountAt,Nat.cast_sum,mul_sum]
  have hl : 0 ≤ a.outerLoadAt R := le_max_left _ _
  have amount : 0.300*(a.offPathCountAt R:ℝ) ≤
      a.outerLoadAt R + ((P.search R).rankSaving/(Column.v:ℝ) +
        ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)) :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  rw [total]
  have charge := mul_le_mul_of_nonneg_left amount (mul_nonneg pr v_pos.le)
  rw [mul_add,mul_add,mul_assoc R.price (Column.v:ℝ) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at charge
  have regions := mul_le_mul_of_nonneg_left (Schedules.region_le_ceiling hc r R)
    (mul_nonneg v_pos.le hl)
  linarith only [charge,regions]

theorem outer_large (hc : IsMetric c) (r : Fin n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (expensive : a.signedReserve K hc r < a.shortfallTotal) : 7.507 < a.outerLoad := by
  by_contra! small
  have h₀ := (mul_le_mul_of_nonneg_right small (Schedules.ceiling_nonneg hc d r)).trans
    (L.reserve_amount hc r)
  exact expensive.not_ge ((t.shortfall_outside hc r full h).trans
    ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ v_pos.le) le_rfl) le_rfl).trans
      (t.reserve_floor hc r unit ht full h)))

end Tracking
end Reservations.Grid.PriceFamily.Played

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def NonstraightPriceComparison : Prop :=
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
      7.507 < a.outerLoad →
      26 ≤ a.offPathCount →
      7.507 < a.uncoveredLoad →
        a.afterBridges ≤ t.retainedReserve K hc (Fin.last n)

theorem pathEstimates_of_nonstraight_price (price : NonstraightPriceComparison) : PathEstimates := by
  apply pathEstimates_of_remaining_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost _ _ large _
  have weighted := t.outer_large hc (Fin.last n) unit ht full hb cost
  have count : 26 ≤ a.offPathCount := by
    by_contra! small
    have cap : (a.offPathCount:ℝ) ≤ 25 := by exact_mod_cast (show a.offPathCount ≤ 25 by omega)
    linarith only [weighted.trans_le a.outerLoad_le,cap]
  exact price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost weighted count large

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_nonstraight_price
