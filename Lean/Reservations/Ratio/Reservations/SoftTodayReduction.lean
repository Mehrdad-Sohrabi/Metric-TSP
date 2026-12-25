import Reservations.SoftTodayGain
import Reservations.PathTodayReduction

/-!
# Residual local price comparison for the integrality proof

The soft-gap requirement is paid by the actual prescribed, middle and
ordinary labels. It remains sufficient to prove the local price
comparison on the reduced support of the price argument.
-/
noncomputable section
namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def OpenPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).OpenPrice J →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem soft_of_open_price (price : OpenPriceComparison) : PathSoftComparison := by
  apply soft_of_softComparison
  intro n c x D hx L hn hc unit full T hT W P hP a t h
  exact t.softComparison_of_price_remainder full h (t.gain_paid hc full h)
    (price L hn hc unit full T hT W P hP a t h)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.soft_of_open_price
