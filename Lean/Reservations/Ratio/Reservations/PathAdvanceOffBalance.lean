import Reservations.PathAdvanceOffContacts
import Reservations.PathAdvanceTurnResidual

/-!
# Counting only actual inner failures on nonstraight blocks

On a block contributing to the positive shortfall, the price gap is at most
.209 times the number of inner failures, minus .008. Each such failure
also requires the available separator or component budget. Keep the
smaller of this estimate and the isolate estimate on every block before
taking regional maxima and sums.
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


def hardInner (J : Finset (Piece n)) : ℕ :=
  if 0 < P.offPathUnits A G J then P.innerFailures J else 0

def hardContact (J : Finset (Piece n)) : ℕ :=
  if 0 < P.offPathUnits A G J then
    (q.separatorIsolates J).card + 2*((q.heavyClasses (B.heavy J) J).card - 1)
  else 0

def hardWeight (J : Finset (Piece n)) : ℝ :=
  min (0.300*(P.offPathUnits A G J:ℝ))
    (max 0 (0.209*(P.hardInner A G J:ℝ)-0.008))

theorem hardInner_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (J : Finset (Piece n)) : P.hardInner A G J ≤ 2 * P.hardContact A G J := by
  rw [hardInner,hardContact]
  split
  next active =>
    have pos := (P.offPath_support A G active).1
    obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
    have mem := (mem_filter.mp hj).1
    have h : 0 < P.localGap A G J := (q.cutDeficit_nn mem).trans_lt price
    have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
    have hr := r.prior.shape.support.shape.focused.rel
    have lim := inner_separator_limit hr (B.basis J mem)
      (q.portion_forest A.tree mem) (B.fixed_on A.extendsFixed mem)
    rw [innerFailures]
    omega
  simp

theorem hardWeight_le (J : Finset (Piece n)) :
    P.hardWeight A G J ≤ 0.209*(P.hardInner A G J:ℝ) :=
  (min_le_right _ _).trans (max_le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (sub_le_self _ (by norm_num)))

theorem hardWeight_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (J : Finset (Piece n)) :
    P.shortfall A G J ≤ R.price*(Column.v:ℝ)*P.hardWeight A G J := by
  have old := P.offPath_limit A G hx hq hs hf hsat hp J
  have pr := mul_nonneg (show 0 ≤ R.price from (d.positive _).le) v_pos.le
  by_cases act : 0 < P.offPathUnits A G J
  · have pos := (P.offPath_support A G act).1
    have ne := (P.offPath_support A G act).2.1
    obtain ⟨hj,active,price,_⟩ := P.shortfall_support A G hx pos
    have h : 0 < P.localGap A G J := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
    have init : P.shortfall A G J ≤ R.price*(Column.v:ℝ)*P.localGap A G J := by
      refine (sub_le_self _ (P.extraBid_nn A G J _)).trans ?_
      rw [requested,ite_eq_left (And.intro hj active)]
      exact (sub_le_self _ (mul_nonneg (d.positive R.level).le
        (add_nonneg (P.rebateAt_nn hx J) (P.softMargin_nn A G J)))).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (q.cutDeficit_nn (mem_filter.mp hj).1)) pr)
    rw [hardWeight,hardInner,ite_eq_left act,mul_min_of_nonneg _ _ pr]
    refine le_min old (init.trans (mul_le_mul_of_nonneg_left (le_max_of_le_right ?_) pr))
    linarith only [P.inner_price A G hx hq hs hf hsat hp hj h ne]
  have eh : P.offPathUnits A G J = 0 := Nat.eq_zero_of_not_pos act
  rw [hardWeight,eh,Nat.cast_zero,mul_zero,min_eq_left (le_max_left _ _)]
  simpa [eh] using old

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def hardInnerAt (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).hardInner (a.dirs R) (a.pairs.earlier R) J

def hardInnerCount := ∑ R, a.hardInnerAt R

def hardContactAt (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).hardContact (a.dirs R) (a.pairs.earlier R) J

def hardContactCount := ∑ R, a.hardContactAt R

def hardTotal (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).hardWeight (a.dirs R) (a.pairs.earlier R) J

def innerLoadAt (R) := max 0
  (a.hardTotal R -
    ((P.search R).rankSaving/(Column.v:ℝ) +
      ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)))

def innerLoad := ∑ R, a.innerLoadAt R

theorem innerLoad_le :
    a.innerLoad ≤ 0.209*(a.hardInnerCount:ℝ) := by
  rw [innerLoad,hardInnerCount,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun R _ => max_le (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ?_
  refine (sub_le_self _ (add_nonneg (div_nonneg ((P.search R).rankSaving_nn hx) v_pos.le)
    (sub_nonneg.mpr ((P.bases.optimized R).coverAt_cut hx)))).trans ?_
  rw [hardInnerAt,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun J _ =>
    (P.search R).hardWeight_le (a.dirs R) (a.pairs.earlier R) J

namespace Tracking
variable {a} (t : a.Tracking)

theorem innerCount_le (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    a.hardInnerCount ≤ 2 * a.hardContactCount := by
  rw [hardInnerCount,hardContactCount,mul_sum]
  refine sum_le_sum fun R _ => ?_
  rw [hardContactAt,mul_sum]
  exact sum_le_sum fun J _ =>
    (P.search R).hardInner_limit (a.dirs R) (a.pairs.earlier R) hx (full R)
      (ordinary L R) (a.funded R) (h.saturated R) (h.parallel R) J

theorem shortfall_inner (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    a.shortfallTotal ≤
      (Column.v:ℝ)*(a.innerLoad*Schedules.priceCeiling hc d r) + P.rankCredit +
        (Column.v:ℝ)*(P.coverCredit-a.usedCover) := by
  rw [shortfallTotal,innerLoad,sum_mul,mul_sum,rankCredit,P.coverCredit_eq,usedCover,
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
    Q.hardWeight_limit D G hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
      (h.parallel R) J) ?_)
  have total : (∑ J ∈ (L.localPlan R).cyclic, Q.hardWeight D G J) = a.hardTotal R := rfl
  rw [← mul_sum,total]
  have hl : 0 ≤ a.innerLoadAt R := le_max_left _ _
  have amount : a.hardTotal R ≤
      a.innerLoadAt R + ((P.search R).rankSaving/(Column.v:ℝ) +
        ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)) :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have charge := mul_le_mul_of_nonneg_left amount (mul_nonneg pr v_pos.le)
  rw [mul_add,mul_add,mul_assoc R.price (Column.v:ℝ) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at charge
  have regions := mul_le_mul_of_nonneg_left (Schedules.region_le_ceiling hc r R)
    (mul_nonneg v_pos.le hl)
  linarith only [charge,regions]

theorem inner_large (hc : IsMetric c) (r : Fin n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (expensive : a.signedReserve K hc r < a.shortfallTotal) : 7.507 < a.innerLoad := by
  by_contra! small
  have h₀ := (mul_le_mul_of_nonneg_right small (Schedules.ceiling_nonneg hc d r)).trans
    (L.reserve_amount hc r)
  exact expensive.not_ge ((t.shortfall_inner hc r full h).trans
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

def SeparatorPriceComparison : Prop :=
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
      7.507 < a.innerLoad →
      36 ≤ a.hardInnerCount →
      18 ≤ a.hardContactCount →
      7.507 < a.outerLoad →
      26 ≤ a.offPathCount →
      7.507 < a.uncoveredLoad →
        a.afterBridges ≤ t.retainedReserve K hc (Fin.last n)

theorem pathEstimates_of_separator_price (price : SeparatorPriceComparison) : PathEstimates := by
  apply pathEstimates_of_nonstraight_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost weighted count large
  have h₀ := t.inner_large hc (Fin.last n) unit ht full hb cost
  have inner : 36 ≤ a.hardInnerCount := by
    by_contra! small
    have cap : (a.hardInnerCount:ℝ) ≤ 35 := by exact_mod_cast (show a.hardInnerCount ≤ 35 by omega)
    linarith only [h₀.trans_le a.innerLoad_le,cap]
  have cont : 18 ≤ a.hardContactCount := by
    have := t.innerCount_le full hb
    omega
  exact price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    h₀ inner cont weighted count large

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_separator_price
