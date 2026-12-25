import CloudKeepCheckedPurchase
import CloudKeepBatchPlan
import CloudCoverRunner
import CloudSupportFloor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Signed candidates from the same metric and trace as the path program -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM DirectedLP
open ComputableInPolyTime Reservations.Paper.Basis
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000
set_option quotPrecheck false

def signedData (p : Paper.Batch) : CandidateInput :=
  (programData p,p.2.1.1.1.2.2.2.1)

def signedTours (sign : Signer) : More :=
  fun p => achievedTours SmallCut.solve sign (signedData p)

section
attribute [local irreducible] encList encPair encUnary encNat encRat programData
  completeProgram achievedTours SmallCut.solve

theorem signedData_time :
    ComputableInPolyTime signedData batchEncoding candidateEnc := by
  have r := (id' (encIn:=batchEncoding)).snd'.fst'.fst'.fst'.snd'.snd'.snd'.fst'
  unfold signedData
  exact programData_time.prod r

attribute [local irreducible] signedData

theorem signedTours_time {sign : Signer} (hs : SignPoly sign) :
    ComputableInPolyTime (signedTours sign) batchEncoding toursEncoding := by
  have t := achievedTours_poly SmallCut.solve_poly hs Cable.shortcut_poly
  unfold signedTours
  exact t.comp signedData_time
end

noncomputable section
variable {n : ℕ} {old : Prices (n+1)} {xs : List ℚ} {z : ℚ}
local notation "c₀" => divided old z
local notation "result₀" => constructForest (input old,xs)
local notation "s₀" => (result₀).1.2.2.2.2
local notation "data₀" => ((((input c₀,s₀),xs),n),(result₀).2.1)

theorem signedData_batch {n : ℕ} (d : Prices (n+1)) (a : List ℚ) :
    let result := constructForest (input d,a)
    signedData (batch (input d,a)) =
      (programData (batch (input d,a)), result.1.2.2.2.1) := rfl

attribute [local irreducible] programData batch constructForest signedData achievedTours

theorem signedTours_floor {sign : Signer}
    (norm : (result₀).1.2.2.1 = input c₀)
    (floor : Spread.Floor (signedTours sign) old xs z) :
    Beats c₀ uniform (achievedTours SmallCut.solve sign ((data₀),(result₀).1.2.2.2.1)) := by
  unfold Spread.Floor signedTours at floor
  rw [signedData_batch,programData_batch,norm] at floor
  exact floor

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.signedTours_time
#print axioms Reservations.Paper.Keep.Checked.signedTours_floor
