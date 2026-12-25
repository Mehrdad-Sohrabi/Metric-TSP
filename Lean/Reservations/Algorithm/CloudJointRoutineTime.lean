import CloudJointRoutine
import CloudJointParityTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit cost of the complete parity calculation for a supplied
reconstruction procedure -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2700000
set_option maxRecDepth 9500

abbrev choicesCode := encPair indexCode (encPair indexCode (encPair indexCode indexCode))
abbrev contentCode := encPair choicesCode sidesCode
abbrev entryCode := encPair encNat contentCode
abbrev entriesCode := encList entryCode
abbrev routineCode := encPair ordinaryCode entriesCode
abbrev actionCode := encPair historyCode entryCode
abbrev kitCode := encPair routineCode historyCode

section
attribute [local irreducible] encUnary encNat encList encPair

theorem atEntry_poly :
    ComputableInPolyTime (fun p : History × Entry => atEntry p.1 p.2)
      actionCode bitCode := by
  have list := (listReverse bitCode).comp (fst historyCode entryCode)
  exact listGetD_binary (encA:=bitCode) (false,false) list (snd historyCode entryCode).fst'

theorem live_poly :
    ComputableInPolyTime (fun p : History × Entry => live p.1 p.2)
      actionCode encBool :=
  bool_and' (bool_not.comp atEntry_poly.fst') (bool_not.comp atEntry_poly.snd')

theorem fixed_poly :
    ComputableInPolyTime (fun p : History × Entry => fixed p.1 p.2)
      actionCode indexCode := by
  have options := (snd historyCode entryCode).snd'.fst'.snd'
  exact ite' atEntry_poly.fst' options.snd'.fst'
    (ite' atEntry_poly.snd' options.snd'.snd' options.fst')

theorem history_count :
    ComputableInPolyTime (fun s : History => s.length) historyCode encNat :=
  unary_to_binary.comp (length_list bitCode)

theorem advancing_poly :
    ComputableInPolyTime (fun p : History × Entry => advancing p.1 p.2)
      actionCode encBool :=
  bool_and' live_poly (binary_lt' (snd historyCode entryCode).fst'
    (history_count.comp (fst historyCode entryCode)))

theorem skipped_poly :
    ComputableInPolyTime (fun p : History × Entry => skipped p.1 p.2)
      actionCode encBool :=
  bool_not.comp (decide_eq' (snd historyCode entryCode).fst'
    (history_count.comp (fst historyCode entryCode)))

attribute [local irreducible] atEntry fixed live advancing skipped

theorem initEdges_poly :
    ComputableInPolyTime (fun p : Routine × History => initEdges p.2 p.1)
      kitCode linksCode := by
  have r := fst routineCode historyCode
  have s := snd routineCode historyCode
  have fixedList := mapWith fixed_poly s r.snd'
  have active := filterWith live_poly s r.snd'
  have pair := (snd encNat contentCode).fst'.fst'
  have labels := (ComputableInPolyTime.map pair).comp active
  have g := (listAppend indexCode).comp (r.fst'.fst'.prod fixedList)
  exact (listAppend indexCode).comp (g.prod labels)

theorem probeEdges_poly :
    ComputableInPolyTime (fun p : Routine × History => probeEdges p.2 p.1)
      kitCode linksCode := by
  have r := fst routineCode historyCode
  have s := snd routineCode historyCode
  have kept := filterWith skipped_poly s r.snd'
  have fixedList := mapWith fixed_poly s kept
  have active := filterWith advancing_poly s r.snd'
  have pair := (snd encNat contentCode).fst'.fst'
  have labels := (ComputableInPolyTime.map pair).comp active
  have g := (listAppend indexCode).comp (r.fst'.fst'.prod fixedList)
  exact (listAppend indexCode).comp (g.prod labels)

attribute [local irreducible] initEdges probeEdges

theorem prepare_poly :
    ComputableInPolyTime (fun p : Routine × History => prepare p.1 p.2)
      kitCode probeCode := by
  have r := fst routineCode historyCode
  have s := snd routineCode historyCode
  have xs := (ComputableInPolyTime.map (snd encNat contentCode).snd').comp r.snd'
  have pos := listGetD_binary (encA:=sidesCode) ([],[]) xs (history_count.comp s)
  exact (initEdges_poly.prod r.fst'.snd').prod (probeEdges_poly.prod pos)

theorem solve_poly {α : Type} {e : α ↪ List Bool}
    {count : α → ℕ} {build : α × History → Routine}
    (hc : ComputableInPolyTime count e encUnary)
    (hb : ComputableInPolyTime build (encPair e historyCode) routineCode) :
    ComputableInPolyTime (solve count build) e historyCode :=
  plan_poly hc (prepare_poly.comp (hb.prod (snd e historyCode)))

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.solve_poly
