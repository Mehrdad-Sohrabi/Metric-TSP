import Reservations.SpokeAdvanceReceipt
import Reservations.SpokeAdvanceBound
import Reservations.SpokeAdvanceChargeBound
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A sufficient joint inequality using one weighted mean of the completion
fees. The ranked connectors and greedy tree are held fixed across cutoffs. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open PriceIntervals
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
  {events : Finset ℝ} (P : Spokes.Partition events)

def assessedFee (a : Cell) :=
  if ha : a ∈ P.cells then
    FinalRefund.feeBound (levels L rx) (board L rx full) (legal P ha) hc hT W
  else 0

def meanFee := meanPayment P (assessedFee W hc rx full hT P)

theorem mean_fee_paid : meanFee W hc rx full hT P ≤ W.bonus := by
  simpa only [meanFee,zero_mul,zero_add] using
    (meanPayment_le P (a:=0) (b:=W.bonus) (f:=assessedFee W hc rx full hT P)
      (fun a ha => by
        rw [assessedFee,dite_eq_left ha,zero_mul,zero_add]
        exact FinalRefund.fee_paid (levels L rx) (board L rx full) (legal P ha) hc hT W))

theorem mean_spoke_paid :
    spokeCost W hc rx (charge rx full P) (meanFee W hc rx full hT P) ≤
      charge rx full P + 2.70 * Grid.floorPrice L hc := by
  refine (min_le_right _ _).trans ?_
  linarith only [mean_fee_paid W hc rx full hT P]

theorem mean_fee_rate :
    meanFee W hc rx full hT P ≤
      FinalRefund.splitRate (levels L rx) (board L rx full) * meanHeight := by
  rw [←add_zero (FinalRefund.splitRate _ _ * meanHeight)]
  apply meanPayment_le
  intro z hz
  rw [assessedFee,dite_eq_left hz,add_zero,mul_comm]
  exact FinalRefund.fee_rate (levels L rx) (board L rx full) (legal P hz) hc hT W

theorem mean_fee_exposure :
    meanFee W hc rx full hT P ≤
      PriorityRefund.exposureRate (levels L rx) (board L rx full) * meanHeight := by
  rw [←add_zero (PriorityRefund.exposureRate _ _ * meanHeight)]
  apply meanPayment_le
  intro z hz
  rw [assessedFee,dite_eq_left hz,add_zero,mul_comm]
  exact PriorityRefund.fee_exposure (levels L rx) (board L rx full) (legal P hz) hc hT W

/-- A cutoff-independent upper bound using only the later unselected
steps, charged with the smaller of their secondary count and their
integrated payment after the first two links. -/
theorem mean_fee_capped :
    meanFee W hc rx full hT P ≤
      PriorityRefund.secondaryBill (levels L rx) (board L rx full) W meanHeight := by
  apply PriorityRefund.mean_capped
  intro z hz
  rw [assessedFee,dite_eq_left hz]
  exact PriorityRefund.fee_capped (levels L rx) (board L rx full) (legal P hz) hc hT W

def MeanLedger (cost : ℝ) : Prop :=
  ∃ events : Finset ℝ, ∃ P : Spokes.Partition events,
    cost + spokeCost W hc rx (charge rx full P) (meanFee W hc rx full hT P) ≤ factorBill W hc

theorem mean_deliver (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K)
    {price : Fin L.m → ℝ} {b child cost : ℝ}
    (bound : (∑ i, rest rx W price i) + b - child ≤ cost)
    (fund : MeanLedger W hc rx full hT cost) :
    let g := metricData hn hc hx unit hK
    ∃ (A : Additional) (other : Fin L.m → ℝ), Modified W hc (g.H d.u) (g.D d.u) A ∧
      (∀ i, L.price i * price i ≤ spendable W i + other i) ∧
      (∑ i, other i) + b - child ≤ 13.51*A.split + 1.04*A.later + 2.70*A.spokes := by
  intro g
  obtain ⟨events,P,pay⟩ := fund
  have tour := average_tour rx W full hc hT P (assessedFee W hc rx full hT P) hn unit hK
    (fun a ha Y v => by
      rw [assessedFee,dite_eq_left ha]
      exact FinalRefund.exact_le (levels L rx) (board L rx full) (legal P ha) hc hT Y W v)
  let B : Receipt rx W (g.H d.u) (g.D d.u) :=
    ⟨charge rx full P,meanFee W hc rx full hT P,tour⟩
  exact receipt_join B hc (options_valid W hn hc unit hK hT)
    ((add_le_add bound le_rfl).trans pay)

theorem mean_of_pointwise {b : ℝ}
    (pay : ∀ a, ∀ ha : a ∈ P.cells, b +
      spokeCost W hc rx (charge rx full P)
        (FinalRefund.feeBound (levels L rx) (board L rx full) (legal P ha) hc hT W) ≤ 0) :
    b + spokeCost W hc rx (charge rx full P) (meanFee W hc rx full hT P) ≤ 0 := by
  have hn : P.cells.Nonempty := by
    by_contra! h
    have eq := P.mean (by norm_num)
    rw [h,sum_empty] at eq
    norm_num at eq
  let f := assessedFee W hc rx full hT P
  obtain ⟨z,hz,best⟩ := exists_max_image _ f hn
  have le : meanPayment P f ≤ f z := by
    simpa using (meanPayment_le P (a:=0) (b:=f z) (f:=f)
      (fun t ht => by simpa using best t ht))
  have eq : f z = FinalRefund.feeBound (levels L rx) (board L rx full) (legal P hz) hc hT W :=
    by rw [show f z = assessedFee W hc rx full hT P z from rfl,assessedFee,dite_eq_left hz]
  exact (add_le_add le_rfl (spokeCost_mono W hc rx _ (le.trans_eq eq))).trans (pay z hz)

section
variable {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}

theorem mean_final_components (W : Realized L T) (rx : RationalData x)
    (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)
    (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {outstanding child : ℝ} {S : Finset (Fin L.m)} (covered : Covered W rx H far full S)
    {events : Finset ℝ} (P : Spokes.Partition events)
    (paid : (∑ i ∈ Sᶜ, netBill rx H far W i) + outstanding - child +
      spokeCost W hc rx (charge rx full P) (meanFee W hc rx full hT P) ≤ 0) :
    MeanLedger W hc rx full hT ((∑ i, finalBill rx H far W i) + outstanding - child) := by
  refine ⟨events,P,?_⟩
  rw [net_total]
  linarith only [paid,unpaid_le W rx H far full covered,
    uncovered_bound W rx H far full hc hT,factor_value W hc]

end
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.mean_spoke_paid
#print axioms Reservations.Assembly.Discount.Cutoff.mean_final_components
#print axioms Reservations.Assembly.Discount.Cutoff.mean_deliver
