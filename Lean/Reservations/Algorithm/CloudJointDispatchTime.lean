import CloudJointDispatch
import CloudJointKitTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit complexity of the adaptive quotient and parity routine -/
namespace Reservations.Paper.Cable
open Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 8800
abbrev commandCode := encPair encBool (encPair pairRowCode supplyCode)
abbrev faceCode := encPair entryCode (encPair indexCode encBool)
abbrev orientationCode := encPair historyCode faceCode
abbrev provisionCode := encPair (encList commandCode) (encList faceCode)
abbrev dispatchCode := encPair linksCode (encPair bandsCode provisionCode)

section
attribute [local irreducible] encBits encPair encList encNat encUnary encRat

theorem unmask_poly : ComputableInPolyTime unmask encBits nodeCode := by
  have size := (length_list encBool).comp bitsToList
  have test := listGetD_binary (encA:=encBool) false
    (fst (encList encBool) encNat) (snd (encList encBool) encNat)
  exact filterWith test bitsToList (binary_range.comp size)

theorem command_poly : ComputableInPolyTime command commandCode outputRowCode := by
  have sel := fst encBool (encPair pairRowCode supplyCode)
  have p := snd encBool (encPair pairRowCode supplyCode)
  have r := orderFrom_poly.comp p.snd'
  have side := unmask_poly.comp r.fst'
  have last := r.snd'.snd'.snd'
  have row := side.prod (p.fst'.snd'.fst'.prod last.fst')
  exact ite' sel (p.fst'.prod (const [])) (row.prod last.snd'.snd')

theorem turn_poly : ComputableInPolyTime turn faceCode entryCode := by
  have r := fst entryCode (encPair indexCode encBool)
  have left := (snd entryCode (encPair indexCode encBool)).fst'
  have a := r.snd'.fst'
  have swapped := a.snd'.snd'.snd'.prod a.snd'.snd'.fst'
  exact r.fst'.prod ((a.fst'.prod (left.prod swapped)).prod r.snd'.snd')

theorem showSide_poly :
    ComputableInPolyTime (fun p : History × Face => showSide p.1 p.2)
      orientationCode entryCode := by
  have s := fst historyCode faceCode
  have r := snd historyCode faceCode
  have on := live_poly.comp (s.prod r.fst')
  exact ite' (bool_and' on r.snd'.snd') (turn_poly.comp r) r.fst'

attribute [local irreducible] command turn showSide

theorem fill_poly : ComputableInPolyTime (fun x : Dispatch × History => fill x.1 x.2)
    (encPair dispatchCode historyCode) sheetCode := by
  have r := fst dispatchCode historyCode
  have s := snd dispatchCode historyCode
  have rows := (ComputableInPolyTime.map command_poly).comp r.snd'.snd'.fst'
  have entries := mapWith showSide_poly s r.snd'.snd'.snd'
  exact r.fst'.prod (r.snd'.fst'.prod (rows.prod entries))

theorem runDispatch_poly {α : Type} {e : α ↪ List Bool}
    {count : α → ℕ} {data : α × History → Dispatch}
    (hc : ComputableInPolyTime count e encUnary)
    (hd : ComputableInPolyTime data (encPair e historyCode) dispatchCode) :
    ComputableInPolyTime (runDispatch count data) e answerCode :=
  runBatch_poly hc (fill_poly.comp (hd.prod (snd e historyCode)))

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.runDispatch_poly
