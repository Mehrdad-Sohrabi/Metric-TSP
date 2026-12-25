import CloudSecondZero
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading the loss and gain targets for the represented profiles -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}

variable (L : (C.δ.scan C.hh).Allocation)

theorem single_loss_rate (q : D.SinglePair j) (hz : L.Z j = .single q) :
    lossCap L j = if D.pairedChild j then 1/16
      else 1/16 - (L.gains.numbers j).τ/(4*16384*(Signed.T:ℝ)) := by
  unfold lossCap extraE
  rw [hz,(Profile.single q).calibrated.reserve,ite_eq_right q.single]
  by_cases pair : D.pairedChild j <;>
    norm_num [Profile.code,pair,Selection.number,Signed.T,T] <;> ring

theorem single_gain_rate (q : D.SinglePair j) (hz : L.Z j = .single q) :
    gainMin L j ≤ 33/256 + SelectiveScan.extra D L.gains.numbers j/(4*16384*(Signed.T:ℝ)) := by
  unfold gainMin extraE extraK
  rw [hz,D.rates_g_single]
  by_cases pair : D.pairedChild j
  · norm_num [Profile.code,pair,Selection.number,SelectiveScan.extra]
  norm_num [Profile.code,pair,Selection.number,SelectiveScan.extra,Signed.T,T]
  linarith only [(L.gains.numbers j).combine]

theorem double_rates (h : D.Doubled j) (hz : L.Z j = .double h) :
    lossCap L j = 0 ∧ gainMin L j = 60/256 := by
  have no : Selection.number (Profile.double h).code ≠ 100 := by
    simp only [Profile.code,doubleCode]
    split_ifs <;> decide
  unfold lossCap gainMin extraE extraK
  rw [hz,(Profile.double h).calibrated.reserve,ite_eq_left h.double,D.rates_g_double]
  simp [no]

end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.single_gain_rate
#print axioms Reservations.Paper.Fair.Search.Select.double_rates
