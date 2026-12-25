import CloudCoverFairAllocation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The second-comparison threshold needs only a collapse ceiling
and a designation-wise gain floor. It does not require computation
of the probabilities of all recursive scan outcomes. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 11300

variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype Ω] {S : D.SelectiveScan Ω} (a : S.Allocation)

def extraE (j : J) : ℝ :=
  if number (a.Z j).code = 100 then (5/6)*(a.gains.numbers j).τ/16384 else 0

def extraK (j : J) : ℝ :=
  let N := a.gains.numbers j
  if number (a.Z j).code = 100 then (5/6)*(N.τ+N.ρ-443)/16384 else 0

def lossCap (j : J) : ℝ :=
  ((a.Z j).rates.c:ℝ) - 3*extraE a j/(10*T)

def gainMin (j : J) : ℝ :=
  ((a.Z j).rates.g:ℝ) + 3*(2*extraE a j-extraK a j)/(10*T)

def secondFloor (m r t L g : ℝ) :=
  m*(7/12) + (max r 0+max t 0)*(1/2+g/12) + (min r 0+min t 0)*(7/12) -
    max (m-(max r 0+max t 0)/2) 0 * L/3

def floorPrice [Fintype I] (u : I → ℝ) (r t m : J → ℝ) :=
  (∑ i, u i * (7/12)) +
    ∑ j, secondFloor (m j) (r j) (t j) (lossCap a j) (gainMin a j)

theorem allowance (hh : D.Distinct) (g : D.Regular) (j : J) :
    S.Allow j (a.Z j).rates (extraE a j) (extraK a j) :=
  S.allowances hh g a.gains j

theorem loss_le_cap (hh : D.Distinct) (g : D.Regular) (j : J) :
    S.loss j ≤ lossCap a j := by
  have h := (allowance a hh g j).collapse
  unfold lossCap T
  unfold T at h
  ring_nf at h ⊢
  linarith only [h]

theorem gain_ge_min (hh : D.Distinct) (g : D.Regular) (j : J) (b : Bool) :
    gainMin a j ≤ S.gain j b := by
  have h := (allowance a hh g j).gain b
  unfold gainMin T
  unfold T at h
  ring_nf at h ⊢
  linarith only [h]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.loss_le_cap
#print axioms Reservations.Paper.Fair.gain_ge_min
