import Reservations.PathAdvanceFiltered

/-!
# Paying only for the remaining disputes

An outstanding block has already deducted its own cut deficit. Retain
only the difference between the full tree saving and the sum of those
deductions. Charges from one block can use savings from any other block,
even if the two blocks lie at different price levels.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def disputedCountAt (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).disputedLeaves (a.dirs R) (a.pairs.earlier R) J

def disputedCount := ∑ R, a.disputedCountAt R

def filteredLoadAt (R) := max 0
  (0.300*(a.outsideCountAt R:ℝ) + 0.019071*(a.disputedCountAt R:ℝ) -
    ((P.search R).rankSaving/(Column.v:ℝ) +
      ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)))

def filteredLoad := ∑ R, a.filteredLoadAt R

theorem filteredLoad_le :
    a.filteredLoad ≤ 0.300*(a.outsideCount:ℝ) + 0.019071*(a.disputedCount:ℝ) := by
  rw [filteredLoad,outsideCount,disputedCount,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun R _ => max_le ?_ (sub_le_self _ (add_nonneg (div_nonneg
    ((P.search R).rankSaving_nn hx) v_pos.le) (sub_nonneg.mpr ((P.bases.optimized R).coverAt_cut hx))))
  exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

def signedReserve (K : Labels n) (hc : IsMetric c) (r : Fin n) :=
  (Column.v:ℝ)*(a.availableReserve hc r + a.treeCredit + a.editCredit) +
    budgetCredit P K + a.exchangeCredit K - P.rebateCredit - a.marginTotal +
    (Column.v:ℝ)*(P.coverCredit-a.usedCover)

namespace Tracking
variable {a} (t : a.Tracking)

theorem reserve_floor (hc : IsMetric c) (r : Fin n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    (Column.v:ℝ)*L.rootReserve hc r + P.rankCredit +
      (Column.v:ℝ)*(P.coverCredit-a.usedCover) ≤ a.signedReserve K hc r := by
  have reserve : L.rootReserve hc r +
      (P.rankCredit + P.rebateCredit + a.marginTotal)/(Column.v:ℝ) ≤ a.availableReserve hc r := by
    have credit : P.rankCredit + P.rebateCredit ≤ a.searchSurplus :=
      le_sub_iff_add_le'.mpr (P.rank_total_price full a.dirs a.funded a.pairs.earlier)
    rw [t.margin_exact hc full h.soft]
    refine add_le_add ?_ (div_le_div_of_nonneg_right
      (add_le_add (credit.trans (le_add_of_nonneg_right a.openingSurplus_nn)) le_rfl) v_pos.le)
    unfold Schedules.rootReserve freeLocal Schedules.pressureSpent
    linarith only [L.pressure_at_top]
  have roll := mul_le_mul_of_nonneg_left reserve v_pos.le
  rw [mul_add,mul_div_cancel₀ _ v_pos.ne'] at roll
  have hb : 0 ≤ budgetCredit P K := sub_nonneg.mpr (P.price_budget hc unit ht)
  have he : 0 ≤ a.exchangeCredit K := le_max_left _ _
  rw [signedReserve]
  linarith only [roll,hb,he,mul_nonneg v_pos.le (a.treeCredit_nn hc r full h.saturated),
    mul_nonneg v_pos.le a.editCredit_nn]

theorem retained_of_signed (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (small : a.shortfallTotal ≤ a.signedReserve K hc r) :
    a.afterBridges ≤ t.retainedReserve K hc r := by
  apply le_of_mul_le_mul_left _ v_pos
  rw [signedReserve] at small
  rw [retainedReserve,mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne']
  linarith only [small,t.bridges_cut full h]

theorem shortfall_filtered (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    a.shortfallTotal ≤
      (Column.v:ℝ)*(a.filteredLoad*Schedules.priceCeiling hc d r) + P.rankCredit +
        (Column.v:ℝ)*(P.coverCredit-a.usedCover) := by
  rw [shortfallTotal,filteredLoad,sum_mul,mul_sum,rankCredit,P.coverCredit_eq,usedCover,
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
    Q.filtered_limit D G hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
      (h.parallel R) (h.shares R) J) ?_)
  rw [← mul_sum]
  have total : (∑ J ∈ (L.localPlan R).cyclic, Q.remainingUnits D G J) =
      0.300*(a.outsideCountAt R:ℝ) + 0.019071*(a.disputedCountAt R:ℝ) := by
    rw [outsideCountAt,disputedCountAt,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,
      ← sum_add_distrib]
    rfl
  have hl : 0 ≤ a.filteredLoadAt R := le_max_left _ _
  have amount : 0.300*(a.outsideCountAt R:ℝ) + 0.019071*(a.disputedCountAt R:ℝ) ≤
      a.filteredLoadAt R + ((P.search R).rankSaving/(Column.v:ℝ) +
        ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)) :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  rw [total]
  have charge := mul_le_mul_of_nonneg_left amount (mul_nonneg pr v_pos.le)
  rw [mul_add,mul_add,mul_add,mul_assoc R.price (Column.v:ℝ) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at charge
  have regions := mul_le_mul_of_nonneg_left (Schedules.region_le_ceiling hc r R)
    (mul_nonneg v_pos.le hl)
  linarith only [charge,regions]

theorem filtered_large (hc : IsMetric c) (r : Fin n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (expensive : a.signedReserve K hc r < a.shortfallTotal) : 7.507 < a.filteredLoad := by
  by_contra! small
  have h₀ := (mul_le_mul_of_nonneg_right small (Schedules.ceiling_nonneg hc d r)).trans
    (L.reserve_amount hc r)
  exact expensive.not_ge ((t.shortfall_filtered hc r full h).trans
    ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ v_pos.le) le_rfl) le_rfl).trans
      (t.reserve_floor hc r unit ht full h)))

end Tracking
end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.retained_of_signed
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.filtered_large
