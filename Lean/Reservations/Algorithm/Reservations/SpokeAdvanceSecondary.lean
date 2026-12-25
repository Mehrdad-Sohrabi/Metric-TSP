import Reservations.SpokeAdvanceBlocks
import Reservations.SpokeAdvanceRegions
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The reserved toll pays every omission at a selected site, including
all additional omissions in the ordered extension. The only remaining
positive debits are low secondary links at unselected steps. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 1700000
set_option maxRecDepth 8600
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {i : Fin L.m}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "μ" => Windows.floorPrice d
local notation "𝑋" => total J A hh hT W
local notation "𝑑" => debit J A hh hT W

theorem fee_secondary :
    FinalRefund.feeBound J A hh hc hT W ≤ ∑ j ∈ J, ∑ i ∈ (A j).P.sitesᶜ, 𝑑 j i :=
  (FinalRefund.fee_ordered J A hh hc hT W).trans (ordered_secondary J A hh hc hT W)

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.fee_secondary
