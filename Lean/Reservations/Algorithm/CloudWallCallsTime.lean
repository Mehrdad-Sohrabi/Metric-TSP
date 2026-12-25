import CloudWallCalls
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Binary running time for sorting inputs and the accompanying menus. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
abbrev bookCode := encPair trialCode tableCode
abbrev serviceCode := encPair bookCode entryCode
section
attribute [local irreducible] encPair encList encRat encNat encUnary encBool
attribute [local irreducible] zone clients Mate.loss announce menu

theorem markCall_poly : ComputableInPolyTime
    (fun p : (Trial × List Entry) × Entry => markCall p.1.1 p.1.2 p.2) serviceCode encBool := by
  have p := id' (encIn:=serviceCode)
  have b := p.fst'.fst'
  have n := b.fst'.fst'.fst'.fst'
  have z := zone_poly.comp p.snd'
  have ctx := (n.prod p.fst'.snd').prod z
  have loss := Mate.loss_poly.comp ((b.prod z).prod (clients_poly.comp ctx))
  exact announce_poly.comp ((ctx.prod loss).prod p.snd')

theorem calls_poly : ComputableInPolyTime
    (fun p : Trial × List Entry => calls p.1 p.2) bookCode tableCode :=
  filterWith markCall_poly id' (snd trialCode tableCode)

theorem service_poly : ComputableInPolyTime
    (fun p : (Trial × List Entry) × Entry => service p.1.1 p.1.2 p.2) serviceCode pinMenuCode := by
  have p := id' (encIn:=serviceCode)
  exact menu_poly.comp (p.fst'.prod ((zone_poly.comp p.snd').prod p.snd'.fst'.snd'.fst'))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.calls_poly
#print axioms Reservations.Paper.Due.service_poly
