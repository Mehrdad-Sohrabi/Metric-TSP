import Reservations.PathSoftResidual
import Reservations.SoftTodayClosing

/-!
# Unconditional payment for the soft-gap branch of Section 6

The selected tree has the paper's ordinary chords by construction.
The comparison therefore applies in every realized schedule. Outside
cyclic blocks any positive soft gap contradicts the residual test.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ ρ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Grid.PriceFamily.Played.Tracking
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W} (t : a.Tracking)

theorem gain_paid (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (h : t.SoftStrategy) : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).softGap (a.dirs R) (a.pairs.earlier R) J ≤ (P.search R).offset J := by
  intro R J _ hu
  exact (P.search R).soft_bound (a.dirs R) (a.pairs.earlier R) hc hx (full R)
    (h.shares R) rfl hu.1.1.1

theorem total_soft_paid (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (h : t.SoftStrategy) : a.afterSoft ≤ P.chordSaving + α*P.middleTotal := by
  unfold afterSoft PriceFamily.chordSaving PriceFamily.middleTotal PriceFamily.previousMargin
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm α R.price,← mul_add,← (P.search R).offset_total]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun J hj => ?_) (d.positive R.level).le
  by_cases hp : 0 < (P.search R).softGap (a.dirs R) (a.pairs.earlier R) J
  · exact t.gain_paid hc full h R J hj ((P.search R).uncovered_of_pos (a.dirs R)
      (a.pairs.earlier R) hx (full R) (h.shares R) hj (hp.trans_le
        ((P.search R).soft_le (a.dirs R) (a.pairs.earlier R) J)))
  exact (not_lt.mp hp).trans ((P.search R).offset_nn hx J)

theorem comparison_of_price_total (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (h : t.SoftStrategy) (paid : a.afterBridges ≤ L.smallSupport) : a.softComparison :=
  add_le_add (t.total_soft_paid hc full h) (mul_le_mul_of_nonneg_left paid v_pos.le)

end Grid.PriceFamily.Played.Tracking
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.gain_paid
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.total_soft_paid
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.comparison_of_price_total
