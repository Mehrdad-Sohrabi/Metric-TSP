import Reservations.SiteNextReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A secondary site does not spend the margin earmarked for the
two connector plans. Return it to them at the original coefficient. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} (W : Realized L T)

def secondaryCredit (i : Fin L.m) :=
  if L.Principal i then 0 else 14.55 * shareAt W i

theorem secondaryCredit_nn (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (i : Fin L.m) :
    0 ≤ secondaryCredit W i := by
  unfold secondaryCredit
  split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (share_nn hc hT W i)

theorem secondaryCredit_le (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (i : Fin L.m) :
    secondaryCredit W i ≤ 14.55 * shareAt W i := by
  unfold secondaryCredit
  split
  · exact mul_nonneg (by norm_num) (share_nn hc hT W i)
  exact le_rfl

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.secondaryCredit_le
