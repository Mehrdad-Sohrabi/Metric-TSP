import Reservations.SpokeAdvanceCapTour
import Reservations.SpokeAdvanceChargeBound
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The actual selected-site tour, including all physical completion
prices, with both the unchanged and capped raw-cut savings retained
in the incidence bound. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes
set_option maxHeartbeats 3300000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)

theorem earnings_margin :
    earnings rx W ≤ Live.margin (levels L rx) (board L rx full) W (fun _ => highLargeInc L) := by
  rw [earnings,sum_sub_distrib,← levels_sum L rx (Grid.spendable W)]
  exact sub_le_sub (total L rx full) le_rfl

include full hT in
theorem cap_tour (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) :
    let g := Grid.metricData hn hc hx unit ht
    TourAt c (3/2 + g.D d.u - (Grid.baseline W (g.H d.u)).full -
      (Grid.floorPrice L hc + (earnings rx W -
        (18.55 * (priceSlack W - L.joint hc) + Reservations.Directed.childRoom hc L))/2.70)) := by
  intro g
  let A := board L rx full
  have bound := Live.tour (levels L rx) A W hc hT (fun _ => highLargeInc L)
    (fun _ i => weights_sum L i) hn unit ht
  have paid : Live.reserve (levels L rx) A ≤ Reservations.Directed.childRoom hc L :=
    vertices_paid hc rx
  apply bound.mono
  exact sub_le_sub le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (earnings_margin W rx full) (add_le_add le_rfl paid)) (by norm_num)))

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.cap_tour
