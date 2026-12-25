import Reservations.PathAdvanceCutBalance
import Reservations.PathAdvanceCycleLimit

/-!
# The signed price comparison with no heavy-cycle debt

Every retained contribution is at most .05325 per low-degree cut
plus .9485 per nontrivial heavy class, with a deduction of .0003
per heavy cycle. The earlier aggregate bounds remain available.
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

def circuitUnits (_ : PriceRun S B) (J : Finset (Piece n)) : ℕ :=
  1065*(q.lowCuts J).card + 18970*(q.heavyClasses (B.heavy J) J).card - 6*q.cycles J

def circuitCount (J : Finset (Piece n)) : ℕ :=
  if 0 < P.offPathUnits A G J then P.circuitUnits J else 0

def circuitWeight (J : Finset (Piece n)) :=
  min (P.splitWeight A G J) ((P.circuitCount A G J:ℝ) / 20000)

theorem circuitWeight_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (J : Finset (Piece n)) :
    P.shortfall A G J ≤ R.price*(Column.v:ℝ)*P.circuitWeight A G J := by
  have pr := mul_nonneg (show 0 ≤ R.price from (d.positive _).le) v_pos.le
  rw [circuitWeight,mul_min_of_nonneg _ _ pr]
  refine le_min (P.splitWeight_limit A G hx hq hs hf hsat hp J) ?_

  rcases le_or_gt (P.shortfall A G J) 0 with small|pos
  · exact small.trans (mul_nonneg pr (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
  have act : 0 < P.offPathUnits A G J := by
    by_contra! zero
    have old := P.offPath_limit A G hx hq hs hf hsat hp J
    rw [Nat.eq_zero_of_le_zero zero,Nat.cast_zero,mul_zero,mul_zero] at old
    exact pos.not_ge old

  obtain ⟨hj,active,price,_⟩ := P.shortfall_support A G hx pos
  have non := q.cutDeficit_nn (mem_filter.mp hj).1
  have h : 0 < P.localGap A G J := non.trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have ne := (P.offPath_support A G act).2.1
  have bound := P.cycle_independent A G hx hq hs hsat hr
    (P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h) ne
  refine (sub_le_self _ (P.extraBid_nn A G J _)).trans ?_
  rw [requested,ite_eq_left (And.intro hj active)]
  refine (sub_le_self _ (mul_nonneg (d.positive R.level).le
    (add_nonneg (P.rebateAt_nn hx J) (P.softMargin_nn A G J)))).trans
    (mul_le_mul_of_nonneg_left ((sub_le_self _ non).trans ?_) pr)

  rw [circuitCount,ite_eq_left act]

  have diff (i j : ℕ) : (i:ℝ)-j ≤ ((i-j:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show i ≤ (i-j)+j by omega)
  unfold circuitUnits
  refine le_trans ?_ (div_le_div_of_nonneg_right (diff _ _) (by norm_num))
  push_cast
  linarith only [bound]

theorem circuitCount_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) : 0 < P.circuitCount A G J := by
  have pr := mul_nonneg (show 0 ≤ R.price from (d.positive _).le) v_pos.le
  have h := (P.circuitWeight_limit A G hx hq hs hf hsat hp J).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) pr)
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_div,mul_zero] at h
  exact pos.not_ge h

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def circuitUnitsAt (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).circuitCount (a.dirs R) (a.pairs.earlier R) J

def circuitUnitsTotal := ∑ R, a.circuitUnitsAt R

def circuitTotal (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).circuitWeight (a.dirs R) (a.pairs.earlier R) J

def circuitLoadAt (R) := max 0
  (a.circuitTotal R -
    ((P.search R).rankSaving/(Column.v:ℝ) +
      ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)))

def circuitLoad := ∑ R, a.circuitLoadAt R

theorem circuitLoad_le : a.circuitLoad ≤ (a.circuitUnitsTotal:ℝ) / 20000 := by
  rw [circuitLoad,circuitUnitsTotal,Nat.cast_sum,sum_div]
  refine sum_le_sum fun R _ => max_le (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
  refine (sub_le_self _ (add_nonneg (div_nonneg ((P.search R).rankSaving_nn hx) v_pos.le)
    (sub_nonneg.mpr ((P.bases.optimized R).coverAt_cut hx)))).trans ?_
  rw [circuitUnitsAt,Nat.cast_sum,sum_div]
  exact sum_le_sum fun J _ => min_le_right _ _

theorem circuitUnits_large (h : 7.507 < a.circuitLoad) : 150140 < a.circuitUnitsTotal := by
  have lim : (150140:ℝ) < (a.circuitUnitsTotal:ℝ) := by
    linarith only [h.trans_le a.circuitLoad_le]
  exact_mod_cast lim

namespace Tracking
variable {a} (t : a.Tracking)

theorem shortfall_circuit (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    a.shortfallTotal ≤
      (Column.v:ℝ)*(a.circuitLoad*Schedules.priceCeiling hc d r) + P.rankCredit +
        (Column.v:ℝ)*(P.coverCredit-a.usedCover) := by
  rw [shortfallTotal,circuitLoad,sum_mul,mul_sum,rankCredit,P.coverCredit_eq,usedCover,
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
    Q.circuitWeight_limit D G hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
      (h.parallel R) J) ?_)
  have total : (∑ J ∈ (L.localPlan R).cyclic, Q.circuitWeight D G J) = a.circuitTotal R := rfl
  rw [← mul_sum,total]
  have hl : 0 ≤ a.circuitLoadAt R := le_max_left _ _
  have amount : a.circuitTotal R ≤
      a.circuitLoadAt R + ((P.search R).rankSaving/(Column.v:ℝ) +
        ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)) :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have charge := mul_le_mul_of_nonneg_left amount (mul_nonneg pr v_pos.le)
  rw [mul_add,mul_add,mul_assoc R.price (Column.v:ℝ) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at charge
  have regions := mul_le_mul_of_nonneg_left (Schedules.region_le_ceiling hc r R)
    (mul_nonneg v_pos.le hl)
  linarith only [charge,regions]

theorem circuit_large (hc : IsMetric c) (r : Fin n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (expensive : a.signedReserve K hc r < a.shortfallTotal) : 7.507 < a.circuitLoad := by
  by_contra! small
  have h₀ := (mul_le_mul_of_nonneg_right small (Schedules.ceiling_nonneg hc d r)).trans
    (L.reserve_amount hc r)
  exact expensive.not_ge ((t.shortfall_circuit hc r full h).trans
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

def CircuitPriceComparison : Prop :=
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

theorem pathEstimates_of_circuit_price (price : CircuitPriceComparison) : PathEstimates := by
  apply pathEstimates_of_cut_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    splitLoad splitUnits cuts tickets num ifzero branches tests inner count cont weighted outer large
  have h := t.circuit_large hc (Fin.last n) unit ht full hb cost
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    h (a.circuitUnits_large h) ?_ splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).circuitCount_positive (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
    (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_circuit_price
