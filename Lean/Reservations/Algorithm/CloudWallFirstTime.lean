import CloudWallFirst
import CloudWallWindowTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Local call and child listing bounds. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000
set_option maxRecDepth 10500
abbrev announcementCode := encPair (encPair localCode encRat) entryCode
section
attribute [local irreducible] encPair encList encRat encNat encUnary encBool
attribute [local irreducible] trigger area spokes ahead

theorem openCall_poly : ComputableInPolyTime
    (fun p : (List Entry × List Entry × ℚ) × Entry =>
      openCall p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair triggerCode entryCode) encBool := by
  have q := fst triggerCode entryCode
  have yes := filterWith trigger_poly q q.fst'
  have low := filterWith ahead_poly (snd triggerCode entryCode) yes
  exact bool_and' trigger_poly ((listIsEmpty' entryCode).comp low)

attribute [local irreducible] openCall

theorem announce_poly : ComputableInPolyTime
    (fun p : (((ℕ × List Entry) × Zone) × ℚ) × Entry =>
      announce p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) announcementCode encBool := by
  have p := id' (encIn:=announcementCode)
  have M := area_poly.comp p.fst'.fst'
  have F := spokes_poly.comp p.fst'.fst'
  exact openCall_poly.comp ((M.prod (F.prod p.fst'.snd')).prod p.snd')

theorem clients_poly : ComputableInPolyTime
    (fun p : (ℕ × List Entry) × Zone => clients p.1.1 p.1.2 p.2) localCode nodesCode :=
  (ComputableInPolyTime.map (id' (encIn:=entryCode)).snd'.fst'.fst').comp area_poly
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.announce_poly
