import CloudFlexInput
import CloudFlexChoiceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Time certificate for constructing a registration table at a wall
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 640000

abbrev inputRowCode := encPair sidesCode (encPair atlasCode partsCode)
abbrev inputRowsCode := encList inputRowCode
abbrev policyCode := encPair (encPair encUnary encNat) modeCode
abbrev planCode := encPair policyCode inputRowsCode
abbrev registerCode := encPair planCode nodeCode
abbrev PolicyInput := (ℕ × ℕ) × Priority

section
attribute [local irreducible] encUnary encNat encRat encList encPair deposit transitions

theorem seed_poly : ComputableInPolyTime
    (fun p : PolicyInput × InputRow => seed p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair policyCode inputRowCode) seedCode := by
  have hp := fst policyCode inputRowCode
  have hv := snd policyCode inputRowCode
  have hl := mapWith deposit_poly (hp.fst'.snd'.prod hv.fst'.snd') hv.snd'.snd'
  have hc := (hp.fst'.fst'.prod hp.snd').prod hl
  have ht := transitions_poly.comp (hc.prod hv.snd'.fst')
  exact hv.fst'.prod (ht.prod hv.snd'.snd')

attribute [local irreducible] seed routes

theorem initialRoutes_poly : ComputableInPolyTime
    (fun p : PolicyInput × List InputRow => initialRoutes p.1.1.1 p.1.1.2 p.1.2 p.2)
    planCode routesCode := by
  have hp := fst policyCode inputRowsCode
  have hs := mapWith seed_poly hp (snd policyCode inputRowsCode)
  exact routes_poly.comp (hp.fst'.fst'.prod hs)

attribute [local irreducible] initialRoutes signals

theorem register_poly : ComputableInPolyTime
    (fun p : (PolicyInput × List InputRow) × Cell => register p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    registerCode signalsCode := by
  have hp := fst planCode nodeCode
  have hD := snd planCode nodeCode
  exact signals_poly.comp ((hp.fst'.fst'.prod hD).prod (initialRoutes_poly.comp hp))
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.register_poly
