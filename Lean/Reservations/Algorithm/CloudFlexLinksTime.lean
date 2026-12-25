import CloudFlexLinks
import CloudFlexAtlasTime
import CloudFlexInputTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Binary cost of simulating every orientation from a common hierarchy
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 550000

abbrev linkCode := encPair sidesCode partsCode
abbrev wholeLinksCode := encList linkCode
abbrev rawCode := encPair (encPair policyCode nodesCode) wholeLinksCode
abbrev RawInput := (PolicyInput × Cells) × List Link

section
attribute [local irreducible] encUnary encBool encNat encRat encList encPair

theorem oriented_poly : ComputableInPolyTime oriented wholeLinksCode wholeLinksCode := by
  have hv := snd encBool linkCode
  have hs := (hv.fst'.snd'.prod hv.fst'.fst').prod hv.snd'
  have ht := (cons linkCode).comp (hs.prod (const []))
  exact flatMapWith ((cons linkCode).comp (hv.prod ht)) (const true) id'

theorem attachAtlas_poly :
    ComputableInPolyTime (fun p : Atlas × Link => attachAtlas p.1 p.2)
      (encPair atlasCode linkCode) inputRowCode := by
  have ha := fst atlasCode linkCode
  have hv := snd atlasCode linkCode
  exact hv.fst'.prod (ha.prod hv.snd')

attribute [local irreducible] atlas oriented attachAtlas initialRoutes

theorem rawRoutes_poly :
    ComputableInPolyTime (fun p : RawInput =>
      rawRoutes p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) rawCode routesCode := by
  have hp := fst (encPair policyCode nodesCode) wholeLinksCode
  have hj := snd (encPair policyCode nodesCode) wholeLinksCode
  have ha := atlas_poly.comp (hp.fst'.fst'.fst'.prod hp.snd')
  have hu := mapWith attachAtlas_poly ha (oriented_poly.comp hj)
  exact initialRoutes_poly.comp (hp.fst'.prod hu)

attribute [local irreducible] rawRoutes signals

theorem rawSignals_poly :
    ComputableInPolyTime (fun p : RawInput × Cell =>
      rawSignals p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair rawCode nodeCode) signalsCode := by
  have hp := fst rawCode nodeCode
  have hd := snd rawCode nodeCode
  exact signals_poly.comp ((hp.fst'.fst'.fst'.prod hd).prod (rawRoutes_poly.comp hp))
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.rawSignals_poly
