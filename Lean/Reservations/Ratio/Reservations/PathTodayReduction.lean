import Reservations.PathSoftResidual
import Reservations.PathTodayRemainder

/-! # Section 6, localized residuals after all available payments

For the polygon proof the right hand side includes the exact LP
discount and the middle-edge margin in the block where they occur.
The local price proof may restrict to the residual contact cases.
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

theorem softComparison_of_price_remainder (full : ∀ R, (L.localPlan R).Full)
    (h : t.SoftStrategy)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).softGap (a.dirs R) (a.pairs.earlier R) J ≤ (P.search R).offset J)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).OpenPrice J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.softComparison := by
  refine t.softComparison_of_residual_cases full h gain ?_
  intro R J hj _
  exact le_of_not_gt fun hp => hp.not_ge (price R J hj
    ((P.search R).openPrice_of_pos (a.dirs R) (a.pairs.earlier R)
      hx (full R) (ordinary L R) (a.funded R) (h.saturated R) (h.parallel R) hj hp))

end Grid.PriceFamily.Played.Tracking
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.softComparison_of_price_remainder
