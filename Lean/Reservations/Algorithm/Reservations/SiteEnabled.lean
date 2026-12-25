import Reservations.SiteSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The extra direction on a reserved pair
The flag is at the source of the supplementary direction. The
additional incoming amount and its surcharge are at the target.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite
set_option maxHeartbeats 3600000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection)
  (far : Fin L.m → Piece (n+1) → ℝ) (enabled : Fin L.m → Piece (n+1) → Prop)
  (pair : Fin L.m → Piece (n+1) → ℝ)

def enabledAdd (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if Fin.last n ∈ U then 0 else
    (if H.outgoing i U + far i U = 0 ∧ ¬ enabled i U then 0 else (gamma:ℝ)*HeadT1.restore (Grid.excess x U)) +
    (chi:ℝ)*HeadSite.surcharge (Grid.excess x U) (Z.incoming i U + pair i U)

def enabledNet (i : Fin L.m) : ℝ :=
  H.enabledAdd far enabled pair i (L.U i) + H.enabledAdd far enabled pair i (L.V i) -
    Z.ordinary i - (gamma:ℝ) * (far i (L.U i) + far i (L.V i)) -
    (gamma:ℝ) * (pair i (L.U i) + pair i (L.V i))/2

def PairCap : Prop :=
  ∀ i {U}, U ∈ (L.step i).ends →
    H.outgoing i U + far i U + Z.incoming i U/2 + (pair i (L.U i) + pair i (L.V i))/2 ≤ 4 ∧
    (Z.incoming i U + pair i U = 0 ∨
      ordinaryRange (Grid.excess x U) (Z.incoming i U + pair i U))

end Reservations.Assembly.SiteRequests.Selection
