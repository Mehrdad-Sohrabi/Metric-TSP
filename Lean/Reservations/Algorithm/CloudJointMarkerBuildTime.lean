import CloudJointMarkerBuild
import CloudJointCrossingTime
import CloudJointPortTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for preparing the complete marker comparison -/
namespace Reservations.Paper.Cable.MarkerBuild
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1590000
set_option maxRecDepth 10100
abbrev eventCode := encPair Pins.portCode (encPair indexCode encNat)
abbrev pastCode := encPair encNat (encPair indexCode indexCode)
abbrev restCode := encPair Receipt.ticketCode pairRowCode
abbrev listsCode := encPair (encList pastCode) (encList eventCode)
abbrev contextCode := encPair fullCode (encPair linksCode listsCode)
abbrev consultCode := encPair contextCode eventCode
abbrev setupCode := encPair contextCode (encList restCode)
abbrev orderCode := encPair Market.quotesCode restCode

section
attribute [local irreducible] encBits encNat encUnary encRat encList encPair
attribute [local irreducible] Pins.winnerEdge Pins.marked Pins.wire Pins.card

theorem frame_poly : ComputableInPolyTime (fun p : Context × Event => frame p.1 p.2)
    consultCode linksCode := by
  have C := fst contextCode eventCode
  have e := snd contextCode eventCode
  have prior := binary_lt' (snd encNat eventCode).fst'.fst'.snd'.fst' (fst encNat eventCode)
  have before := binary_lt' (snd encNat pastCode).fst' (fst encNat pastCode)
  have earlier := filterWith prior e.fst'.fst'.snd'.fst' C.snd'.snd'.snd'
  have old := filterWith before e.snd'.snd' C.snd'.snd'.fst'
  have labels := (ComputableInPolyTime.map
    (snd Pins.portCode (encPair indexCode encNat)).fst').comp earlier
  have links := snd encNat (encPair indexCode indexCode)
  have a := (ComputableInPolyTime.map links.fst').comp old
  have b := (ComputableInPolyTime.map links.snd').comp old
  have pair := (cons indexCode).comp (e.fst'.snd'.snd'.fst'.fst'.prod (const []))
  have keep := Pins.winnerEdge_poly.comp e.fst'.snd'.snd'.snd'.snd'.snd'
  have fixed := (cons indexCode).comp (keep.prod (const []))
  have r := listAppend indexCode
  have f := r.comp (C.snd'.fst'.prod labels)
  have g := r.comp ((r.comp (f.prod a)).prod b)
  exact r.comp ((r.comp (g.prod pair)).prod fixed)

attribute [local irreducible] frame Crossing.check
theorem rotated_poly : ComputableInPolyTime (fun p : Context × Event => rotated p.1 p.2)
    consultCode encBool := by
  have n := (fst contextCode eventCode).fst'.fst'
  have e := snd contextCode eventCode
  have u := e.fst'.snd'.snd'.snd'.snd'.fst'
  have left := Pins.winnerEdge_poly.comp u
  have tests := Pins.marked_poly.comp u
  have a := (n.prod frame_poly).prod left
  exact bool_not.comp (Crossing.check_poly.comp (a.prod (e.snd'.fst'.prod tests)))

attribute [local irreducible] rotated turn
theorem entry_poly : ComputableInPolyTime (fun p : Context × Event => entry p.1 p.2)
    consultCode MarkerPass.recordCode := by
  have e := snd contextCode eventCode
  have q := (Pins.wire_poly.comp e.fst').fst'
  have both := q.fst'.snd'.snd'
  have changed := turn_poly.comp q
  have r := changed.fst'.prod (changed.snd'.fst'.prod (both.snd'.prod both.fst'))
  exact (ite' rotated_poly r q.fst').prod e.snd'.fst'

theorem site_poly : ComputableInPolyTime (fun p : Context × Event => site p.1 p.2)
    consultCode ChoicesAt.specialCode := by
  have r := Pins.card_poly.comp (snd contextCode eventCode).fst'
  have off := r.fst'.snd'.snd'
  have s := r.fst'.fst'.prod (r.snd'.prod (off.snd'.prod off.fst'))
  exact ite' rotated_poly s r.fst'

theorem ordinary_poly :
    ComputableInPolyTime (fun p : Market.Quotes × Rest => ordinary p.1 p.2)
      orderCode ChoicesAt.normalCode := by
  have q := fst Market.quotesCode restCode
  have r := snd Market.quotesCode restCode
  have a := r.snd'.snd'.fst'
  have b := r.snd'.snd'.snd'
  have alt := r.fst'.snd'.fst'
  have u := r.snd'.fst'
  have side := u.prod (Receipt.pairs_poly.comp (u.prod r.fst'.snd'.snd'))
  have first := (Receipt.cheap_poly.comp (q.prod (b.prod alt))).prod side
  have last := (Receipt.cheap_poly.comp (q.prod (a.prod alt))).prod side
  exact r.fst'.fst'.prod (a.prod (first.prod last))

attribute [local irreducible] entry site ordinary Receipt.tariff

theorem program_poly :
    ComputableInPolyTime program setupCode MarkerPass.programCode := by
  have b := fst contextCode (encList restCode)
  have l := snd contextCode (encList restCode)
  have rows := (ComputableInPolyTime.map (snd Receipt.ticketCode pairRowCode)).comp l
  exact (b.snd'.fst'.prod rows).prod (mapWith entry_poly b b.snd'.snd'.snd')

theorem menu_poly :
    ComputableInPolyTime menu setupCode ChoicesAt.menuCode := by
  have b := fst contextCode (encList restCode)
  have l := snd contextCode (encList restCode)
  have quotes := Receipt.tariff_poly.comp b.fst'
  have tests := mapWith ordinary_poly quotes ((listReverse restCode).comp l)
  exact (mapWith site_poly b b.snd'.snd'.snd').prod tests

end
end Reservations.Paper.Cable.MarkerBuild
#print axioms Reservations.Paper.Cable.MarkerBuild.program_poly
#print axioms Reservations.Paper.Cable.MarkerBuild.menu_poly
