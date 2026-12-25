import Reservations.SiteStopGeometry
import Reservations.SiteAccessValue
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The restoration refund at a stopped member
The root exemption and muted directions already cost zero. The
geometric test applies to the remaining original directions.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection) (rx : RationalData x)
  (a : Fin L.m → ℝ)

def stoppedAt (i : Fin L.m) (U : Piece (n+1)) :=
  if Fin.last n ∉ U ∧ geometricStop L U ∧
      (enabled L rx i U ∨ H.outgoing i U + farPortion L a i U ≠ 0)
  then (gamma:ℝ)*HeadT1.restore (Grid.excess x U) else 0

def stoppedRefund (i : Fin L.m) :=
  H.stoppedAt rx a i (L.U i) + H.stoppedAt rx a i (L.V i)

theorem stoppedAt_nonneg (i : Fin L.m) (U : Piece (n+1)) : 0 ≤ H.stoppedAt rx a i U := by
  unfold stoppedAt
  split
  · exact mul_nonneg gamma_nn (HeadT1.restore_nn _)
  exact le_rfl

theorem stoppedRefund_nonneg (i : Fin L.m) : 0 ≤ H.stoppedRefund rx a i :=
  add_nonneg (H.stoppedAt_nonneg rx a i _) (H.stoppedAt_nonneg rx a i _)

end Reservations.Assembly.SiteRequests.Selection
#print axioms Reservations.Assembly.SiteRequests.Selection.stoppedRefund_nonneg
