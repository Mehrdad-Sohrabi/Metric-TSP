import Reservations.PathFrontier

/-! # Global estimates for marked and exposed residual terminals -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

open Grid Paths.Search
def creationTotal := ∑ R, R.price * (L.localPlan R).creation
def frontierTotal := ∑ R, R.price * (L.localPlan R).frontierCost
def markSum := ∑ R, R.price * (L.localPlan R).markTotal
def rankFees := ∑ R, R.price * (L.localPlan R).rankOverhead

theorem creation_nonneg : 0 ≤ L.creationTotal :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (L.localPlan R).creation_nn

theorem frontier_nonneg : 0 ≤ L.frontierTotal :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    (sum_nonneg fun _ hs => (L.localPlan R).frontier_nn hx hs)

theorem marks_nonneg : 0 ≤ L.markSum :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (L.localPlan R).markTotal_nn

theorem rankFees_nonneg : 0 ≤ L.rankFees :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ((L.localPlan R).rankOverhead_nn hx)

theorem frontier_plus : L.frontierTotal + L.unpriced ≤ aboveMass (d := d) := by
  rw [frontierTotal,unpriced,aboveMass,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((L.localPlan R).frontier_high hx) (d.positive R.level).le

theorem frontier_limit : 2*L.frontierTotal ≤ aboveMass (d := d) := by
  rw [frontierTotal,aboveMass,mul_sum]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((L.localPlan R).frontier_twice hx) (d.positive R.level).le

theorem terminal_count (full : ∀ R, (L.localPlan R).Full) :
    L.termRank + L.QC + L.creationTotal ≤ L.missing + L.frontierTotal + L.rankFees +
      L.QX/oddsQ + L.markSum + L.HT/(2*thresholdQ) := by
  rw [termRank,QC,creationTotal,missing,frontierTotal,rankFees,QX,markSum,HT,sumFinal,
    sum_div,sum_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_div_assoc,mul_div_assoc,← mul_add,← mul_add,← mul_add,← mul_add,← mul_add,← mul_add,
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  have h := (L.localPlan R).rank_price hx (full R)
  unfold incidental at h
  linarith only [h]

def terminalQuote :=
  1.4334*Nsites L + 2.31995*L.missing + 1.88722*L.QO + 0.86974*L.QC +
    2.49471*L.QX + 1.65101*L.HO + 1.96699*L.HT +
    1.43927*(L.frontierTotal + L.rankFees + L.markSum - L.creationTotal)

def rankQuote (K : Labels n) :=
  priceError d K + L.terminalQuote + 0.329*(L.finalExcess + topAllowance d)

theorem terminal_limit (full : ∀ R, (L.localPlan R).Full) (K : Labels n) :
    L.pathCap K ≤ L.rankQuote K := by
  rw [rankQuote,pathCap,pathFees,terminalQuote]
  have h := L.terminal_count full
  norm_num [oddsQ,Incidence.odds,thresholdQ,Incidence.paperPolicy,Column.theta] at h
  linarith only [h,L.path_nonneg.2.2.1,L.path_nonneg.2.2.2.2.2]

theorem ranked_path (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (A : TreeFamily L)
    (hp : L.FirstPlan A.block) :
    (A.links hc ht).path + L.roomTotal A.block + 0.329*L.cycleRefund ≤ L.rankQuote K :=
  (L.path_quote hn hc ht full A hp).trans (L.terminal_limit full K)

end Schedules

end Reservations.Bands
