import CloudJointTable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for selecting a complete list of tests -/
namespace Reservations.Paper.Cable.ChoicesAt
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 950000
set_option maxRecDepth 8800

abbrev srcCode := encPair indexCode (encPair nodeCode linksCode)
abbrev srcsCode := encList srcCode
abbrev twinsCode := encPair srcCode srcCode
abbrev specialCode := encPair encNat (encPair srcCode twinsCode)
abbrev normalCode := encPair encNat (encPair indexCode twinsCode)
abbrev menuCode := encPair (encList specialCode) (encList normalCode)

section
attribute [local irreducible] encPair encList encNat encUnary

theorem special_poly :
    ComputableInPolyTime (fun q : History × Special => special q.1 q.2)
      (encPair historyCode specialCode) srcCode := by
  have r := snd historyCode specialCode
  have s := (listReverse bitCode).comp (fst historyCode specialCode)
  have a := listGetD_binary (encA:=bitCode) (false,false) s r.fst'
  have t := r.snd'
  exact ite' a.fst' t.snd'.fst' (ite' a.snd' t.snd'.snd' t.fst')

theorem normal_poly :
    ComputableInPolyTime (fun q : Rows × Normal => normal q.1 q.2)
      (encPair linksCode normalCode) srcCode := by
  have t := snd linksCode normalCode
  have held := listGetD_binary (encA:=indexCode) (0,0) (fst linksCode normalCode) t.fst'
  have u := t.snd'.fst'
  have keep := bool_or' (decide_eq' held u) (decide_eq' held (u.snd'.prod u.fst'))
  exact ite' keep t.snd'.snd'.fst' t.snd'.snd'.snd'

theorem select_poly :
    ComputableInPolyTime (fun q : Menu × History × Rows => select q.1 q.2)
      (encPair menuCode answerCode) srcsCode := by
  have t := fst menuCode answerCode
  have a := snd menuCode answerCode
  have first := mapWith special_poly a.fst' t.fst'
  have last := mapWith normal_poly a.snd' t.snd'
  exact (listAppend srcCode).comp (first.prod last)
end
end Reservations.Paper.Cable.ChoicesAt
#print axioms Reservations.Paper.Cable.ChoicesAt.select_poly
