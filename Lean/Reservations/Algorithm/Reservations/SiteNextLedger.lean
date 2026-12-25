import Reservations.SiteNextBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A scalar contact inequality with no assumed quotes or trees (§§11–12)

The finite maximum over valid connector families and the minimum
completion fee are defined for every input. Once the site inequality
is proved at this price, the three additional comparisons follow.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
open PriceIntervals

variable (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
local notation "𝒥" => levels L rx
local notation "𝒜" => board L rx full

def PaidAt (cost : ℝ) {events : Finset ℝ} (P : Spokes.Partition events) :=
  ∀ a, ∀ ha : a ∈ P.cells,
    ∀ Y, ∀ v : Valid (family (𝒥) (𝒜) (legal P ha) hc hT) Y,
    cost + spokeCost W hc rx (charge rx full P)
      (exactFee (𝒥) (𝒜) (legal P ha) hc hT Y W v) ≤ factorBill W hc

def Ledger (cost : ℝ) : Prop :=
  ∃ events : Finset ℝ, ∃ P : Spokes.Partition events, PaidAt W hc rx full hT cost P

theorem paid_of_due {cost : ℝ} {events : Finset ℝ} (P : Spokes.Partition events)
    (price : ∀ a, ∀ ha : a ∈ P.cells,
      cost + spokeCost W hc rx (charge rx full P)
        (due (𝒥) (𝒜) (legal P ha) hc hT W) ≤ factorBill W hc) :
    Ledger W hc rx full hT cost := by
  refine ⟨events,P,fun a ha Y v => ?_⟩
  exact le_trans (add_le_add le_rfl (spokeCost_mono W hc rx _
    (fee_paid (𝒥) (𝒜) (legal P ha) hc hT Y W v))) (price a ha)

theorem ledger_deliver (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K)
    {price : Fin L.m → ℝ} {b child cost : ℝ}
    (bound : (∑ i, rest rx W price i) + b - child ≤ cost)
    (fund : Ledger W hc rx full hT cost) :
    let g := metricData hn hc hx unit hK
    ∃ (A : Additional) (other : Fin L.m → ℝ), Modified W hc (g.H d.u) (g.D d.u) A ∧
      (∀ i, L.price i * price i ≤ spendable W i + other i) ∧
      (∑ i, other i) + b - child ≤ 13.51*A.split + 1.04*A.later + 2.70*A.spokes := by
  intro g
  obtain ⟨events,P,pay⟩ := fund
  obtain ⟨a,ha,Y,v,B,ch,release⟩ := make_receipt rx W full hc hT P hn unit hK
  refine receipt_join B hc (options_valid W hn hc unit hK hT) ?_
  rw [ch,release]
  exact (add_le_add bound le_rfl).trans (pay a ha Y v)

theorem ledger_transfer (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K)
    {price : Fin L.m → ℝ} {b child cases surviving : ℝ}
    (bound : (∑ i, rest rx W price i) + b ≤ cases + surviving)
    (fund : Ledger W hc rx full hT (cases + surviving - child)) :
    let g := metricData hn hc hx unit hK
    ∃ (A : Additional) (other : Fin L.m → ℝ), Modified W hc (g.H d.u) (g.D d.u) A ∧
      (∀ i, L.price i * price i ≤ spendable W i + other i) ∧
      (∑ i, other i) + b - child ≤ 13.51*A.split + 1.04*A.later + 2.70*A.spokes :=
  ledger_deliver W hc rx full hT hn unit hK (sub_le_sub bound le_rfl) fund

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.ledger_transfer
#print axioms Reservations.Assembly.Discount.Cutoff.paid_of_due
