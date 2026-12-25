import Reservations.PathNextScope
import Reservations.SoftNextClosed

/-!
# §6.7. Restriction of the price estimate to blocks with isolated terminals
-/
noncomputable section
namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5400000
set_option maxRecDepth 10000

def IsolatedPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).TightSupport J →
        1 ≤ ((L.localPlan R).isolates J).card →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem tight_of_isolated_price (price : IsolatedPriceComparison) : TightPriceComparison := by
  intro n c x D hx L hn hc unit full T hT W P hP a t h R J hj paid
  by_cases hi : ((L.localPlan R).isolates J).card = 0
  · exact (P.search R).no_isolates_paid (a.dirs R) (a.pairs.earlier R) hx (full R)
      (ordinary L R) (a.funded R) (h.saturated R) (h.parallel R) hj hi
  exact price L hn hc unit full T hT W P hP a t h R J hj paid (by omega)

theorem open_of_isolated_price (price : IsolatedPriceComparison) : OpenPriceComparison :=
  open_of_tight_price (tight_of_isolated_price price)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.open_of_isolated_price
