import Reservations.JointSpokeContacts
import Reservations.SitePairCorrection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Fee at an active spoke on the second branch. -/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def spokeFee (i : Fin L.m) :=
  if i ∈ activeSpokes L rx ∧ bothTouched L i then 0.062563 * L.price i else 0

theorem spokeFee_nonneg (i : Fin L.m) : 0 ≤ spokeFee L rx i := by
  rw [spokeFee]
  split
  · exact mul_nonneg (by norm_num) (sitePrice_nonneg L i)
  exact le_rfl
end Reservations.Assembly.Discount
