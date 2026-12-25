import Reservations.CloudJointBridge
import Reservations.CloudSecondaryCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The regular sites use two connector comparisons against the same
tour bound. Secondary sites can also return their unspent shares. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules
open Discount.Cutoff Spokes
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}

def Regular (L : d.Schedules hx) (i : Fin L.m) :=
  ¬ Triangle.Exceptional L i (Triangle.finalKey L (L.site i))

def connectorRoom (W : Realized L T) : ℝ :=
  W.plan.oldPrice x (Windows.clipped d) + 1/2 - tourOpt c + ∑ i, if L.Principal i then 0 else W.balance i + W.unspent i

end Reservations.Manuscript.Sparse.Shore
