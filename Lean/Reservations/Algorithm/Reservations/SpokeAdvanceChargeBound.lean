import Reservations.SpokeAdvanceIntegrate
import Reservations.SpokeAdvanceVertices
import Reservations.SiteTodaySelect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A single partition funding the two terms of the logarithmic
spoke estimate. The reached pieces use the integrated slack, and
each distinct contacted final child uses its own arrival credit. -/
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

theorem vertex_member (j : ℤ) (U : Piece (n+1))
    (mem : U ∈ (contacts L rx j).contacts.image Prod.snd) :
    Vertices.assigned L j U := by
  obtain ⟨e,h,eq⟩ := mem_image.mp mem
  subst U
  obtain ⟨hi,hv⟩ := (contacts L rx j).mem_contacts.mp h
  obtain ⟨hf,_,_,_,small,_⟩ := mem_filter.mp (members L hv).1
  exact ⟨L.site e.1,(mem_filter.mp hi).2,hf,small⟩

theorem vertices_paid :
    (∑ j ∈ levels L rx, 0.118 * d.s j * vPrice L rx j) ≤
      Reservations.Directed.childRoom hc L :=
  Vertices.spend L hc (levels L rx) (fun j => (contacts L rx j).contacts.image Prod.snd)
    (fun j _ U h => vertex_member rx j U h)

include hT in
theorem piece_coverage :
    Thresholds.Covered P (losses L rx full) T := by
  intro j _ a ha
  rw [losses,dite_eq_left (legal P ha)]
  let A := board L rx full j
  let w := window d j (legal P ha)
  exact ⟨_,_,A.prefix_data w hT,A.rent w hT⟩

include hT in
theorem charge_paid :
    charge rx full P ≤ 18.55 * priceSlack W + Reservations.Directed.childRoom hc L := by
  have credit := Thresholds.integrated P (losses L rx full) W hc hT (piece_coverage rx full hT P)
  have h : charge rx full P = 18.55 * Thresholds.worth P (losses L rx full) +
      ∑ j ∈ levels L rx, 0.118 * d.s j * vPrice L rx j := by
    rw [charge,Thresholds.worth,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Spokes.budget,paidPieces,Windows.floorPrice,mul_assoc]
  rw [h]
  exact add_le_add (mul_le_mul_of_nonneg_left credit (by norm_num)) (vertices_paid hc rx)

include hT in
theorem charge_exists :
    ∃ events : Finset ℝ, ∃ P : Spokes.Partition events,
      charge rx full P ≤ 18.55 * priceSlack W + Reservations.Directed.childRoom hc L := by
  obtain ⟨Q⟩ : Nonempty (Spokes.Partition (Thresholds.events L (levels L rx))) :=
    PriceIntervals.partition _ (by norm_num)
  exact ⟨_,Q,charge_paid W hc rx full hT Q⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.charge_exists
