import Reservations.SpokeAdvanceChargeBound
import Reservations.SpokeAdvanceReceipt
import Reservations.SpokeAdvanceFloorLayer
import Reservations.SpokeAdvanceFloorTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Applied §11 estimates. The same unchanged-cell integral is available
both in the bound on sampled losses and in the physical edited tour. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
  (P : Spokes.Partition (Thresholds.events L (levels L rx)))

include hT in
theorem piece_regional :
    Thresholds.RegionalCover P (losses L rx full) T := by
  intro j _ a ha
  rw [losses,dite_eq_left (legal P ha)]
  let A := board L rx full j
  let w := window d j (legal P ha)
  exact ⟨_,_,A.prefix_data w hT,A.rent w hT,fun _ h => A.locate h⟩

include hT in
theorem charge_paid_clear :
    charge rx full P ≤ 18.55 * (priceSlack W - Grid.floorPrice L hc) + Reservations.Directed.childRoom hc L := by
  have credit := Thresholds.integrated_both P (losses L rx full) W hc hT (piece_regional rx full hT P)
  have h : charge rx full P = 18.55 * Thresholds.worth P (losses L rx full) +
      ∑ j ∈ levels L rx, 0.118 * d.s j * vPrice L rx j := by
    rw [charge,Thresholds.worth,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Spokes.budget,paidPieces,Windows.floorPrice,mul_assoc]
  rw [h]
  exact add_le_add (mul_le_mul_of_nonneg_left credit (by norm_num)) (vertices_paid hc rx)

include hT in
theorem charge_exists_clear :
    ∃ events : Finset ℝ, ∃ P : Spokes.Partition events,
      charge rx full P ≤ 18.55 * (priceSlack W - Grid.floorPrice L hc) + Reservations.Directed.childRoom hc L := by
  obtain ⟨Q⟩ : Nonempty (Spokes.Partition (Thresholds.events L (levels L rx))) :=
    PriceIntervals.partition _ (by norm_num)
  exact ⟨_,Q,charge_paid_clear W hc rx full hT Q⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.charge_exists_clear

end
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget PriceIntervals Incidence.Plan.Interleaved
set_option maxHeartbeats 3700000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} (rx : RationalData x)
  {T K₀ : Labels (n+1)} (W : Realized L T)
  (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c)
  (hT : Bands.Greedy L.priorityKey T) {events : Finset ℝ}
  (P : Spokes.Partition events)


variable (fee : Cell → ℝ)

theorem average_tour_clear (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K₀)
    (paid : ∀ a, ∀ ha : a ∈ P.cells, ∀ Y,
      ∀ v : Valid (family (levels L rx) (board L rx full) (legal P ha) hc hT) Y,
        exactFee (levels L rx) (board L rx full) (legal P ha) hc hT Y W v ≤ fee a) :
    let g := Grid.metricData hn hc hx unit hK
    TourAt c (3/2 + g.D D.u - (Grid.baseline W (g.H D.u)).full -
      (Grid.floorPrice L hc + W.bonus - meanPayment P fee + (earnings rx W - charge rx full P)/2.70)) := by
  obtain ⟨a,ha,score⟩ := select_after_fee rx W full hc hT P fee
  let F := family (levels L rx) (board L rx full) (legal P ha) hc hT
  let B := networks (levels L rx) (board L rx full) (legal P ha) hc hT
  obtain ⟨Y,valid,claim⟩ := F.tour_with_credit W hn hc unit hK hT
    (Grid.floorPrice L hc) (selected_window_price (levels L rx) (board L rx full)
      (legal P ha) hc hT W)
  obtain ⟨R⟩ := completion_exists (levels L rx) (board L rx full) (legal P ha) hc hT Y W valid
  have t := claim R.switches R.e (B.atTime ∘ R.e) (beforeRepairs R.extra)
    (F.edited Y) R.agree R.price R.restore (add_comm _ _)
  rw [merit,dite_eq_left (legal P ha)] at score
  apply t.mono
  dsimp only [Grid.baseline,B,F]
  have bound : (earnings rx W - charge rx full P)/2.70 ≤
      (networks (levels L rx) (board L rx full) (legal P ha) hc hT).total -
        fee a + meanPayment P fee := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [score]
  linarith only [bound,R.gain,paid a ha Y valid]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.average_tour_clear

