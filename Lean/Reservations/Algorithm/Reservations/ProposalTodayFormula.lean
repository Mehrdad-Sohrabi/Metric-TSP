import Reservations.ProposalTodayOriginal
import Reservations.ProposalFactor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Conversion to the manuscript's original scalar functions

The independent price calculation and the probability calculation
agree by definition, including at all switches of the piecewise terms.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Column
set_option maxHeartbeats 4600000

theorem full_table_price {z : Sites.HeadRow} (hz : z ∈ Sites.headRows)
    {e u T : ℝ} (hn : 0 ≤ e) (hr : e ≤ (z.hi:ℝ))
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ (z.K:ℝ) * min (factorI e u T) (factorY e u T) :=
  Survivor.full_prices hz hn hr hu hi ht hl

theorem assigned_table_price {z : Sites.HeadRow} (hz : z ∈ Sites.headRows)
    {e u T : ℝ} (he : (z.lo:ℝ) ≤ e) (hb : e ≤ (z.hi:ℝ))
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    let l : ℝ := Survivor.Assigned.printed z
    let ξ : ℝ := if e ≤ 0.20 then 0.10 else 0.12
    (z.assigned:ℝ) ≤ (K:ℝ)*min (fullI e u T ξ) (fullY e u T)*
      max 1 ((2*u-2.5*l)/(0.845-3.5*l)) :=
  Survivor.Assigned.printed_price hz he hb hu hi ht hl

theorem capped_table_price {j : ℚ} {u T : ℝ} (hj : 0 ≤ j)
    (he : j < 0.14) (hu : (j:ℝ) < u)
    (hi : u ≤ 0.28) (ht : 0 ≤ T) (hl : T < u-j) :
    (Survivor.capped j:ℝ) ≤ (K:ℝ)*min (factorI j u T) (factorY j u T) :=
  Survivor.cap_bonus hj he hu hi ht hl

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.full_table_price
#print axioms Reservations.Exterior.Proposals.Small.assigned_table_price
#print axioms Reservations.Exterior.Proposals.Small.capped_table_price
