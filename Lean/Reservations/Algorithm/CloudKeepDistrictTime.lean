import CloudKeepDistrict
import CloudKeepMarketTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial generation of a representative for each block -/
namespace Reservations.Paper.Basis.Sections
open Flex Flex.Measure ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1850000
set_option maxRecDepth 8800

abbrev testEnc := encPair entriesCode sidesCode
abbrev rollEnc := encList rowEnc
abbrev forestEnc := encPair entriesCode rollEnc
abbrev localEnc := encPair (encPair encUnary nodesCode) rollEnc

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn access equalCity avoids
attribute [local irreducible] distinctCells

theorem failsAt_poly :
    ComputableInPolyTime (fun z : Test × Cell => failsAt z.1 z.2)
      (encPair testEnc nodeCode) encBool := by
  have a := fst testEnc nodeCode
  have c := snd testEnc nodeCode
  have v := a.fst'.fst'
  have n := v.fst'.fst'
  have l := equalCity_poly.comp ((n.prod a.snd'.fst').prod c)
  have r := equalCity_poly.comp ((n.prod a.snd'.snd').prod c)
  have drop := avoids_poly.comp ((n.prod c).prod a.fst'.snd')
  have hit := access_poly.comp ((v.prod drop).prod a.snd'.fst')
  have check := listedIn_poly.comp ((n.prod hit).prod a.snd'.snd')
  exact bool_and' (bool_not.comp l) (bool_and' (bool_not.comp r) (bool_not.comp check))

theorem robust_poly : ComputableInPolyTime robust testEnc encBool :=
  bool_not.comp (seesWith failsAt_poly id' (fst entriesCode sidesCode).snd')

attribute [local irreducible] robust

theorem belongs_poly :
    ComputableInPolyTime (fun z : Test × Cell => belongs z.1.1 z.1.2 z.2)
      (encPair testEnc nodeCode) encBool := by
  have a := fst testEnc nodeCode
  have c := snd testEnc nodeCode
  exact bool_and' (robust_poly.comp (a.fst'.prod (a.snd'.fst'.prod c)))
    (robust_poly.comp (a.fst'.prod (a.snd'.snd'.prod c)))

theorem district_poly :
    ComputableInPolyTime (fun z : Test => district z.1 z.2) testEnc nodesCode := by
  have v := fst entriesCode sidesCode
  exact distinctCells_poly.comp (v.fst'.fst'.fst'.prod (filterWith belongs_poly id' v.snd'))

theorem within_poly :
    ComputableInPolyTime (fun z : (ℕ × Cells) × Row => within z.1.1 z.1.2 z.2)
      (encPair (encPair encUnary nodesCode) rowEnc) encBool := by
  have x := fst (encPair encUnary nodesCode) rowEnc
  have r := (snd (encPair encUnary nodesCode) rowEnc).fst'.fst'
  exact bool_and' (listedIn_poly.comp (x.prod r.fst')) (listedIn_poly.comp (x.prod r.snd'))

theorem branches_poly :
    ComputableInPolyTime (fun z : (ℕ × Cells) × List Row => branches z.1.1 z.1.2 z.2)
      localEnc rollEnc :=
  filterWith within_poly (fst (encPair encUnary nodesCode) rollEnc)
    (snd (encPair encUnary nodesCode) rollEnc)

attribute [local irreducible] district branches

theorem leads_poly :
    ComputableInPolyTime (fun z : (Graph × List Row) × Row => leads z.1.1 z.1.2 z.2)
      (encPair forestEnc rowEnc) encBool := by
  have g := (fst forestEnc rowEnc).fst'
  have r := snd forestEnc rowEnc
  have k := district_poly.comp (g.prod r.fst'.fst')
  have parts := branches_poly.comp ((g.fst'.fst'.fst'.prod k).prod (fst forestEnc rowEnc).snd')
  exact decide_eq' r (listHeadDWithInput parts r)

theorem delegates_poly :
    ComputableInPolyTime (fun z : Graph × List Row => delegates z.1 z.2)
      forestEnc rollEnc :=
  filterWith leads_poly id' (snd entriesCode rollEnc)

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.delegates_poly
