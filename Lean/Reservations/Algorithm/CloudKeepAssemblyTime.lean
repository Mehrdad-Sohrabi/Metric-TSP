import CloudKeepAssembly
import CloudKeepIdentifyTime
import CloudKeepOriginalTime
import CloudFlexSetupTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for all static wall inputs from unpriced tree data -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

abbrev tableCode := encPair nodesCode (encPair (encList clusterCode) rowsOfSides)
abbrev featuresCode := encPair (encPair fullCode encNat) (encPair marksCode encBool)
abbrev materialCode := encPair featuresCode tableCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair
attribute [local irreducible] setup amountsOf identify paidLinks entries

theorem assemble_poly :
    ComputableInPolyTime assemble materialCode (encList recordCode) := by
  have a := fst featuresCode tableCode
  have t := snd featuresCode tableCode
  have p := a.snd'.fst'
  have b := t.snd'.fst'
  have v := a.fst'.fst'
  have nr := v.fst'.prod a.fst'.snd'
  have price := identify_poly.comp ((v.fst'.prod b).prod t.snd'.snd')
  have j := paidLinks_poly.comp (v.prod price)
  have route := setup_poly.comp (((nr.prod (a.snd'.snd'.prod p.fst')).prod t.fst').prod j)
  have volume := amountsOf_poly.comp j
  exact entries_poly.comp (((nr.prod p).prod (volume.prod route)).prod b)
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.assemble_poly
