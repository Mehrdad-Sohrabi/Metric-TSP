import Reservations.CloudCycleFunding
import Reservations.PathAdvanceBidPrice
import Reservations.PathAdvanceTail

/-! # Keeping the off-cycle credit in the final reserve calculation -/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global Route
open Paths.Polygon.Problem (α)
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def offCost (_P : PriceRun S B) (J : Finset (Piece n)) :=
  R.price * (Column.v:ℝ) * q.regionalExtra J

theorem offCost_nn (hx : x ∈ subtourLP n) (J) : 0 ≤ P.offCost J :=
  mul_nonneg (mul_nonneg (d.positive R.level).le v_pos.le) (q.regionalExtra_nn hx J)

theorem offCost_gap (hx : x ∈ subtourLP n) (bad : P.offCost J < P.shortfall A G J) :
    0 < P.shortfall A G J ∧ J ∈ q.cyclic ∧
      q.regionalExtra J + q.cutDeficit J < P.localGap A G J := by
  have pos := (P.offCost_nn hx J).trans_lt bad
  obtain ⟨hj,active,_,_⟩ := P.shortfall_support A G hx pos
  refine ⟨pos,hj,lt_sub_iff_add_lt.mp (lt_of_mul_lt_mul_left ?_
    (mul_nonneg (d.positive R.level).le v_pos.le))⟩
  refine (bad.trans_le (sub_le_self _ (P.extraBid_nn A G J _))).trans_le ?_
  rw [requested,ite_eq_left (And.intro hj active)]
  exact sub_le_self _ (mul_nonneg (d.positive R.level).le
    (add_nonneg (P.rebateAt_nn hx J) (P.softMargin_nn A G J)))

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W}

namespace Tracking
variable (t : a.Tracking)

theorem retained_of_offCycle (hc : IsMetric c) (r : Fin n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (small : a.shortfallTotal ≤ (Column.v:ℝ)*(L.rootReserve hc r + L.offCycleTotal) + P.rankCredit) :
    a.afterBridges ≤ t.retainedReserve K hc r := by
  have reserve : L.rootReserve hc r + L.offCycleTotal +
      (P.rankCredit + P.rebateCredit + a.marginTotal)/(Column.v:ℝ) ≤ a.availableReserve hc r := by
    have credit : P.rankCredit + P.rebateCredit ≤ a.searchSurplus :=
      le_sub_iff_add_le'.mpr (P.rank_total_price full a.dirs a.funded a.pairs.earlier)
    rw [t.margin_exact hc full h.soft]
    refine add_le_add ?_ (div_le_div_of_nonneg_right
      (add_le_add (credit.trans (le_add_of_nonneg_right a.openingSurplus_nn)) le_rfl) v_pos.le)
    exact le_sub_iff_add_le.mpr (L.offCycle_total hc r)
  have roll := mul_le_mul_of_nonneg_left reserve v_pos.le
  rw [mul_add,mul_div_cancel₀ _ v_pos.ne'] at roll
  have hb : 0 ≤ budgetCredit P K := sub_nonneg.mpr (P.price_budget hc unit ht)
  have he : 0 ≤ a.exchangeCredit K := le_max_left _ _
  apply le_of_mul_le_mul_left _ v_pos
  rw [retainedReserve,mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne']
  linarith only [small,t.bridges_shortfall full h,roll,hb,he,
    mul_nonneg v_pos.le (a.treeCredit_nn hc r full h.saturated),
    mul_nonneg v_pos.le a.editCredit_nn]

theorem retained_of_off_blocks (hc : IsMetric c) (r : Fin n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (paid : ∀ R J, J ∈ (L.localPlan R).cyclic →
      (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J ≤ (P.search R).offCost J) :
    a.afterBridges ≤ t.retainedReserve K hc r := by
  apply t.retained_of_offCycle hc r unit ht full h
  have h₀ : 0 ≤ P.rankCredit :=
    sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ((P.search R).rankSaving_nn hx)
  have h₁ : 0 ≤ L.rootReserve hc r :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 7.507) (Schedules.ceiling_nonneg hc d r)).trans (L.reserve_amount hc r)
  refine le_trans ?_ (le_add_of_nonneg_right h₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) v_pos.le)
  rw [shortfallTotal,Schedules.offCycleTotal,mul_sum]
  refine sum_le_sum fun R _ => ?_
  let Q := P.search R
  let D := a.dirs R
  let G := a.pairs.earlier R
  have init : (∑ J ∈ (L.localPlan R).blocks.blocks, Q.shortfall D G J) ≤
      (∑ J ∈ (L.localPlan R).cyclic, Q.shortfall D G J) := by
    rw [← sum_sdiff (show (L.localPlan R).cyclic ⊆ (L.localPlan R).blocks.blocks from filter_subset _ _)]
    apply add_le_of_nonpos_left
    exact sum_nonpos fun J hj => le_of_not_gt fun pos =>
      (mem_sdiff.mp hj).2 (Q.shortfall_support D G hx pos).1
  refine init.trans ((sum_le_sum (paid R)).trans ?_)
  rw [mul_left_comm,← mul_assoc,mul_sum]
  exact le_rfl

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.retained_of_off_blocks
