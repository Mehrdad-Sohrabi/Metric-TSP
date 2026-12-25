import Reservations.MixedHeadPayment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Keep the unused portion of the mixed tariff at its own region.
This is nonnegative for all three choices of split. -/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules Assembly HeadPole
open Exterior.Controls.Region (Stage)
open scoped Classical

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (M : d.Region → Stage.Split)

def unspent (P : d.Region) :=
  P.price * (tariffBase L M P + (cStar:ℝ)*L.childToll true P - L.splitBill M P)

def unspentTotal := ∑ P : d.Region, unspent L M P

theorem unspent_nonneg (P : d.Region) : 0 ≤ unspent L M P :=
  mul_nonneg (d.positive P.level).le (sub_nonneg.mpr (tariff_penalty L M P))

theorem unspentTotal_nonneg : 0 ≤ unspentTotal L M :=
  sum_nonneg fun P _ => unspent_nonneg L M P

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.unspentTotal_nonneg
