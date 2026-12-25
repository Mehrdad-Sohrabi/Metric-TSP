import CloudFlexWiringMenu
import CloudFlexWiringInputsTime
import CloudFlexWiringOfferTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for the simultaneous attachment pass -/
namespace Reservations.Paper.Attach
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1350000
set_option maxRecDepth 9200

abbrev backboneCode := encPair (encPair nodesCode rowsOfSides) (encPair rowsOfSides deletesCode)
abbrev ordersCode := encPair (encList demandCode) (encList backboneCode)

section
attribute [local irreducible] encNat encRat encList encPair encUnary

theorem insertContacts_poly :
    ComputableInPolyTime (fun p : Sides × Backbone => insertContacts p.1 p.2)
      (encPair rowsOfSides backboneCode) rawInputCode := by
  have hs := fst rowsOfSides backboneCode
  have hb := snd rowsOfSides backboneCode
  exact hb.fst'.prod ((hb.snd'.fst'.prod hs).prod hb.snd'.snd')

attribute [local irreducible] linksFrom assignAll insertContacts

theorem attach_poly :
    ComputableInPolyTime (fun p : ℕ × Orders => attach p.1 p.2)
      (encPair encUnary ordersCode) rowsOfSides := by
  have hn := fst encUnary ordersCode
  have hd := snd encUnary ordersCode
  have hr := assignAll_poly.comp hd.fst'
  exact linksFrom_poly.comp (hn.prod (mapWith insertContacts_poly hr hd.snd'))

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.attach_poly
