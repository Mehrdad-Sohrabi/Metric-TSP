import Reservations.CloudAchievedCharge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Transfer of the two sampling tolerances. Each one is charged
exactly once, including when negative balances exceed the refunds. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 2100000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : d.Schedules hx)

/-- A single inequality from the exterior experiment is sufficient. -/
theorem half_exterior {s b : ℝ}
    (charged : L.mixedScore (HeadT1.bestSplit L) + (s+b)/(extCost:ℝ) +
      (Column.precision:ℝ)/2 ≤ 3/2-uniform + (Column.precision:ℝ) +
        (Collection.extMultiplier:ℝ)*missingMass c x d.u) :
    s+b ≤ exteriorCredit L uniform + (extCost:ℝ)*((Column.precision:ℝ)/2) := by
  have pos : 0 < (extCost:ℝ) :=
    by exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
  unfold exteriorCredit exteriorBase
  have sum : (s+b)/(extCost:ℝ) ≤
      3/2-uniform - (L.mixedScore (HeadT1.bestSplit L) -
        (Collection.extMultiplier:ℝ)*missingMass c x d.u) + (Column.precision:ℝ)/2 := by
    linarith only [charged]
  simpa only [add_mul,mul_comm ((Column.precision:ℝ)/2)] using (div_le_iff₀ pos).mp sum

theorem release_remainder {debt returned γ gain sw rem total direct spare b pole : ℝ}
    (cap : debt + returned ≤ γ*(gain+sw) + rem + total - direct + spare + b + pole)
    (off : sw = 0) (room : rem ≤ returned) :
    debt ≤ γ*gain + total - direct + spare + b + pole := by
  rw [off,add_zero] at cap
  linarith only [room,cap]

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.half_exterior
#print axioms Reservations.Manuscript.Sparse.Shore.release_remainder
