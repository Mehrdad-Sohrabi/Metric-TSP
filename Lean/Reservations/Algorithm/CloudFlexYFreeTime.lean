import CloudFlexYFree
import CloudFlexXHighTime
import CloudKeepLocalTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of free-output and sharing tests -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 1900000
set_option maxRecDepth 9300

abbrev endArg := encPair sourceTestCode encBool

section
attribute [local irreducible] encNat encRat encUnary encList encPair siteData picks branched
attribute [local irreducible] trialRate Sign.low Sign.openEnd Sign.spare Sign.available excess

theorem vacant_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => vacant p.1 p.2)
      sourceTestCode Sign.siteCode := by
  have g := fst evaluationCode nodesCode
  have a := g.snd'.fst'.fst'
  have u := picks_poly.comp (id'.prod a.fst')
  have v := picks_poly.comp (id'.prod a.snd')
  exact siteData_poly.comp ((g.prod (const [])).prod ((u.prod v).prod branched_poly))

theorem topExcess_poly : ComputableInPolyTime topExcess evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have a := g.snd'.fst'.fst'
  exact maxPoly (excess_poly.comp (g.prod a.fst')) (excess_poly.comp (g.prod a.snd'))

attribute [local irreducible] topExcess vacant

theorem vacantTest_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Bool => vacantTest p.1.1 p.1.2 p.2)
      endArg encBool := by
  have h := fst sourceTestCode encBool
  have off := Sign.available_poly.comp ((vacant_poly.comp h).prod (snd sourceTestCode encBool))
  exact bool_and' (rat_lt' (trialRate_poly.comp h.fst') (const k0)) off

theorem shareTest_poly :
    ComputableInPolyTime (fun p : Evaluation × Cells => shareTest p.1 p.2)
      sourceTestCode encBool := by
  have g := fst evaluationCode nodesCode
  have low := Sign.low_poly.comp vacant_poly
  have u := Sign.openEnd_poly.comp (vacant_poly.prod (const false))
  have v := Sign.openEnd_poly.comp (vacant_poly.prod (const true))
  have m := Sign.spare_poly.comp vacant_poly
  have a := rat_lt' (trialRate_poly.comp g) (const k0)
  have b := rat_le' (topExcess_poly.comp g) (const y)
  exact bool_and' a (bool_and' low (bool_and' b (bool_and' u (bool_and' v m))))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.shareTest_poly

