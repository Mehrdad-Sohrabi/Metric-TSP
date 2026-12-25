import Reservations.PathTerminalPay

/-! # Terminal count before supplementing the exposed vertices -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def exposedTotal := ∑ U ∈ q.final, q.exposedFee U
def rankOverhead := ∑ U ∈ q.final, q.rankExcess U
def incidental := q.rankOverhead + q.QX/oddsQ + q.markTotal +
  (∑ U ∈ q.final, q.directInc U)/(2*thresholdQ)

theorem budget_sum : (∑ U ∈ q.final, (q.rankBudget U - q.loss U)) =
    q.exposedTotal + q.incidental := by
  simp only [rankBudget,sum_sub_distrib,sum_add_distrib,← sum_div,q.otherFee_total,
    q.markFee_total,q.endpointFee_total,exposedTotal,incidental,rankOverhead]
  ring

theorem rank_incidence (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.terminalRank + q.QC + 2*q.creation ≤ q.D + q.exposedTotal + q.incidental := by
  have h := q.terminal_budget hx (q.budget_pays hx hq)
  rwa [q.budget_sum,← add_assoc] at h

theorem markTotal_nn : 0 ≤ q.markTotal :=
  sum_nonneg fun _ _ => sum_nonneg fun _ hu => (mem_filter.mp hu).2.2.2.2.le

theorem rankOverhead_nn (hx : x ∈ subtourLP n) : 0 ≤ q.rankOverhead :=
  sum_nonneg fun _ hu => q.rankExcess_nn hx hu

end Reservations.Bands.Region.Schedule
