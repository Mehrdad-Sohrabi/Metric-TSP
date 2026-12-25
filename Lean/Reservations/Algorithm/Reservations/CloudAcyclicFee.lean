import Reservations.CloudAcyclicRemoved
import Reservations.SiteMaskedPrice
import Reservations.SiteExtraAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The restoration charge on a silent mate. -/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite.Access Bands.Region.Schedule
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection) (C : ChildTrees d)
  (far : Fin L.m → Piece (n+1) → ℝ) (en : Fin L.m → Piece (n+1) → Prop)

def mateFee (i : Fin L.m) :=
  if Fin.last n ∉ L.V i ∧ ¬ geometricStop L (L.V i) ∧ ¬ en i (L.V i) ∧ H.outgoing i (L.V i) + far i (L.V i) = 0
  then (gamma:ℝ) * min (HeadT1.restore (Grid.excess x (L.V i)))
    (min (max 0 (mateDifference x (L.step i) - (L.trial i).z)) (removedVolume L C i))
  else 0

theorem mateFee_eq (i : Fin L.m) :
    H.mateFee C far en i =
    if Fin.last n ∉ L.V i ∧ ¬geometricStop L (L.V i) ∧ ¬extraEnabled L en (L.V i) ∧ H.stopAt far (L.V i)
    then (gamma:ℝ) * min (HeadT1.restore (Grid.excess x (L.V i)))
      (min (max 0 (mateDifference x (L.step i) - (L.trial i).z))
        (HeadSite.atChild C (fun _ V => V ∈ L.removals) (L.V i)))
    else 0 := by
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  rw [H.stop_eq i hv,extra_enabled en i hv]
  rfl

end Reservations.Assembly.SiteRequests.Selection
