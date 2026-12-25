import Reservations.SiteNextAutomatic
import Reservations.ProposalNextRemaining
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Only the residual demands after the automatic route plans

The multiplicities may be chosen jointly and independently of the
spoke threshold. For example six split ranks and seven later ranks
fit together, as do twelve split ranks or fourteen later ranks alone.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
variable (W : Realized L T) (rx : RationalData x)
  (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)
  (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)

def RouteResidual (outstanding child : ℝ) : Prop :=
  ∃ b k : ℕ, (b:ℝ)*1.145 + k*1.037 ≤ 14.55 ∧
    ∃ events : Finset ℝ, ∃ P : Spokes.Partition events, ∀ z, ∀ hz : z ∈ P.cells,
    (∑ i ∈ (Route.served W rx H far b k)ᶜ, netBill rx H far W i) + outstanding - child +
      spokeCost W hc rx (charge rx full P)
        (due (levels L rx) (board L rx full) (legal P hz) hc hT W) ≤ 0

theorem Remaining.of_cover {outstanding child : ℝ} {S : Finset (Fin L.m)}
    (covered : Covered W rx H far full S)
    {events : Finset ℝ} (P : Spokes.Partition events)
    (paid : ∀ z, ∀ hz : z ∈ P.cells,
      (∑ i ∈ Sᶜ, netBill rx H far W i) + outstanding - child +
      spokeCost W hc rx (charge rx full P)
        (due (levels L rx) (board L rx full) (legal P hz) hc hT W) ≤ 0) :
    Remaining W rx H far full hc hT outstanding child := by
  refine ⟨events,P,fun z hz => ?_⟩
  exact (add_le_add (sub_le_sub (add_le_add (unpaid_le W rx H far full covered)
    le_rfl) le_rfl) le_rfl).trans (paid z hz)

theorem Remaining.of_routes {outstanding child : ℝ}
    (h : RouteResidual W rx H far full hc hT outstanding child) :
    Remaining W rx H far full hc hT outstanding child := by
  obtain ⟨b,k,price,events,P,paid⟩ := h
  exact Remaining.of_cover W rx H far full hc hT
    (Route.served_covered W rx H far hc hT full price) P paid

theorem routes_ledger {outstanding child : ℝ}
    (h : RouteResidual W rx H far full hc hT outstanding child) :
    Ledger W hc rx full hT ((∑ i, finalBill rx H far W i) + outstanding - child) :=
  remaining_ledger W rx H far full hc hT rfl (Remaining.of_routes W rx H far full hc hT h)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.routes_ledger
