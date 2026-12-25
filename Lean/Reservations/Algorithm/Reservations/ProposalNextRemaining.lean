import Reservations.SiteNextPacks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One exact inequality for uncovered sites, outstanding cells and spoke costs

This combines the independently proved corridor coverage and child transfer.
The remaining inequality refers only to actual site and region data.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
variable (W : Realized L T) (rx : RationalData x)
  (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)
  (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)

def Remaining (outstanding child : ℝ) : Prop :=
  ∃ events : Finset ℝ, ∃ P : Spokes.Partition events, ∀ z, ∀ hz : z ∈ P.cells,
    (∑ i ∈ uncovered W rx H far full, netBill rx H far W i) + outstanding - child +
      spokeCost W hc rx (charge rx full P)
        (due (levels L rx) (board L rx full) (legal P hz) hc hT W) ≤ 0

theorem remaining_ledger {x y child : ℝ} (h : x = y) (p : Remaining W rx H far full hc hT y child) :
    Ledger W hc rx full hT ((∑ i, finalBill rx H far W i) + x - child) := by
  rw [h]
  obtain ⟨events,P,hP⟩ := p
  exact ledger_uncovered W rx H far full hc hT P hP

end Reservations.Assembly.Discount.Cutoff

#print axioms Reservations.Assembly.Discount.Cutoff.remaining_ledger
