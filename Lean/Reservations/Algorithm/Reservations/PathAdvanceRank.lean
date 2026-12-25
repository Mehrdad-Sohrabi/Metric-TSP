import Reservations.PathAdvanceSavings
import Reservations.PathAdvanceConnection

/-!
# §6.4. The actual rank saving is available for pendant charges

At each price level the search may buy fewer edges than the LP rank
estimate allows. The integrated difference is nonnegative and is
disjoint from the prescribed corrections and chord discounts. We retain
it even for the original tree without changing its test orientations.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Polygon.Problem Paths.Search Paths.Graphic Paths.Global
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {hx : x ∈ subtourLP n}

namespace Bands.Region.Schedule.PriceRun
variable {q : Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)

theorem priced_rank_gap (hx : x ∈ subtourLP n) (hq : q.Full)
    (A : RegionalDirections B P.tree) (G : Edges n) (_hf : A.funded S.book) :
    P.paid + R.price*(paperStop*q.attachmentCount + P.chordSaving +
      P.previous A G + Bprime*P.stopped.card +
      (∑ J ∈ q.blocks.blocks, A.premiumGap G S.book P.labels J) + P.rankSaving + P.rebate) ≤
    R.price*(B.common S.book P.tree paperStop +
      ρ*((A.regionBill G).net + q.QO + q.QC + ∑ U ∈ q.final, q.heavyInc U)) := by
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have h₂ := mul_le_mul_of_nonneg_left P.rebate_exact.le hs
  have h₃ := mul_le_mul_of_nonneg_left (B.extra_bridges S.book P.labels hx hq) hs
  have h₄ := mul_le_mul_of_nonneg_left (A.regional_gap G S.book P.labels).le hs
  have h₅ := P.purchase
  unfold selected at h₅
  unfold rankSaving previous BlockTrees.common
  linarith only [h₂,h₃,h₄,h₅]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily
variable {L : d.Schedules hx} {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S)

def rankCredit := ∑ R, R.price*(P.search R).rankSaving

def rebateCredit := ∑ R, R.price*(P.search R).rebate

theorem rebateCredit_nn : 0 ≤ P.rebateCredit :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ((P.search R).rebate_nn hx)

theorem rank_total_price (full : ∀ R, (L.localPlan R).Full)
    (D : P.Directions) (hd : P.admissible D) (G : d.Region → Edges n) :
    P.paid + paperStop*attachments L + P.chordSaving + P.previous D G +
      Bprime*P.completions + P.XP D G + (P.rankCredit + P.rebateCredit) ≤ P.allowance D G := by
  have he : (P.path D G).bill.net =
      ∑ R, R.price*((D R).regionBill (G R)).net := by
    simp only [Blocks.DirectionPlan.bill,path,TestBill.net_total,TestBill.net_scale]
  rw [allowance,he,site_reindex]
  unfold rankCredit rebateCredit XP paid attachments chordSaving previous completions units available selected
    Schedules.missing Schedules.bridgeCredit Schedules.QO Schedules.QC Schedules.HO Schedules.sumFinal
  simp only [mul_sum,sum_div,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  have h := (P.search R).priced_rank_gap hx (full R) (D R) (G R) (hd R)
  unfold BlockTrees.common at h
  unfold PriceRun.selected
  simp only [← mul_sum]
  linarith only [h]

end Grid.PriceFamily

namespace Grid.PriceFamily.Played.Tracking
variable {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W} (t : a.Tracking)

theorem reserve_with_rebate (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    L.rootReserve hc r + (P.rankCredit + P.rebateCredit)/(Column.v:ℝ) ≤ a.availableReserve hc r := by
  have reserve : L.rootReserve hc r ≤ freeLocal hc L r - L.pressureSpent := by
    unfold Schedules.rootReserve freeLocal Schedules.pressureSpent
    linarith only [L.pressure_at_top]
  have credit : P.rankCredit + P.rebateCredit ≤ a.searchSurplus :=
    le_sub_iff_add_le'.mpr (P.rank_total_price full a.dirs a.funded a.pairs.earlier)
  refine add_le_add reserve (div_le_div_of_nonneg_right ?_ v_pos.le)
  exact (credit.trans (le_add_of_nonneg_right a.openingSurplus_nn)).trans
    (le_add_of_nonneg_right (sub_nonneg.mpr (t.total_soft_paid hc full h)))

theorem reserve_with_rank (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    L.rootReserve hc r + P.rankCredit/(Column.v:ℝ) ≤ a.availableReserve hc r :=
  le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right P.rebateCredit_nn) v_pos.le)) (t.reserve_with_rebate hc r full h)

end Grid.PriceFamily.Played.Tracking
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.reserve_with_rank
