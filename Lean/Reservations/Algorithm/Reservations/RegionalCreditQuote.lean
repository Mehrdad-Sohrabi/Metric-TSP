import Reservations.RegionalCreditPath
import Reservations.RegionalCreditFunds
import Reservations.SpokeAdvanceMeanLedger
import Reservations.SpokeAdvanceClear
import Reservations.SpokeAdvanceEarlyTour
import Reservations.SiteNextOffers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Tour bounds with the exact full-tree slack and the common spoke partition.
Both orientations use the same original cost and the same optimum. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Manuscript
set_option maxHeartbeats 3300000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
  (hn : 2 ≤ n) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)

/-- Any routed comparison can claim a gain against this same baseline,
including comparisons that reserve opposite ends of different pairs. -/
def tourRoom := W.plan.oldPrice x (Windows.clipped d) + 1/2 - tourOpt c

include hc hn unit in
theorem offer_le_tourRoom : offerGain W ≤ tourRoom W := by
  unfold tourRoom
  linarith only [tourOpt_le hc (offer_price W (by omega) hc unit)]

include hT in
theorem tourRoom_eq :
    let g := metricData (by omega) hc hx unit ht
    (baseline W (g.H d.u)).full + (priceSlack W + W.bonus + tourRoom W) =
      3/2 + g.D d.u - tourOpt c := by
  intro g
  have edge (i) : W.plan.oldIncome x (Windows.clipped d) i =
      W.gain i + W.debit i + W.unspent i := (W.exact_gain i).symm
  simp only [tourRoom,oldPrice,edge,Realized.bonus,sum_add_distrib]
  dsimp only [baseline,g]
  rw [show Windows.clipped d = (fun e => d.adjusted (c e)) by rfl]
  linarith only [full_slack_eq W hc (by omega) unit ht hT]

variable {events : Finset ℝ} (P : Spokes.Partition events)

def spokeQuote (H D₀ : ℝ) :=
  3/2 + D₀ - (baseline W H).full -
    (Grid.floorPrice L hc + W.bonus - meanFee W hc rx full hT P + (earnings rx W - charge rx full P)/2.70)

theorem spoke_quote_bound :
    let g := metricData (by omega) hc hx unit ht
    tourOpt c ≤ spokeQuote W hc rx full hT P (g.H d.u) (g.D d.u) := by
  intro g
  apply tourOpt_le hc
  exact average_tour_clear rx W full hc hT P (assessedFee W hc rx full hT P) (by omega) unit ht
    (fun a ha Y v => by
      rw [assessedFee,dite_eq_left ha]
      exact FinalRefund.exact_le (levels L rx) (board L rx full) (legal P ha) hc hT Y W v)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.tourRoom_eq
#print axioms Reservations.Assembly.Discount.Cutoff.offer_le_tourRoom
