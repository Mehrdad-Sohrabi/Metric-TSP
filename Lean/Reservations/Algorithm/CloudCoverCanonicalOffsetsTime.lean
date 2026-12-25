import CloudCoverCanonicalWiresTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Build the triangular dependency graph in polynomial time and
compute the position of a designated mate. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

abbrev alongEnc := encPair sheetEnc rowTagEnc

section
attribute [local irreducible] encUnary encNat encList encPair coordinates flood trees
  chords primary other plant mate loose omitTree crosses leftRows

theorem touches_poly :
    ComputableInPolyTime (fun p : (Sheet × LinkedRow) × LinkedRow =>
      touches p.1.1 p.1.2 p.2) (encPair alongEnc rowTagEnc) encBool := by
  have h := fst alongEnc rowTagEnc
  have v := snd alongEnc rowTagEnc
  have d := bool_not.comp (beq h.snd'.fst'.fst' v.fst'.fst')
  have a := plant_poly.comp (h.fst'.fst'.prod h.snd')
  have b := mate_poly.comp (h.fst'.fst'.prod v)
  exact bool_and' d (crosses_poly.comp ((h.fst'.prod a).prod b))

attribute [local irreducible] touches

theorem forward_poly :
    ComputableInPolyTime (fun p : Sheet × LinkedRow => forward p.1 p.2)
      alongEnc linksCode := by
  have r := lefts_poly.comp (fst sheetEnc rowTagEnc).snd'
  have e := (fst encNat rowTagEnc).prod (snd encNat rowTagEnc).fst'.fst'
  exact mapWith e (snd sheetEnc rowTagEnc).fst'.fst' (filterWith touches_poly id' r)

attribute [local irreducible] forward

theorem links_poly : ComputableInPolyTime links sheetEnc graphCode := by
  have r := lefts_poly.comp (snd encUnary groupedEnc)
  have v := mapWith (snd encBool rowTagEnc).fst'.fst' (const true) r
  exact v.prod (flatMapWith forward_poly id' r)

attribute [local irreducible] links

theorem offset_poly :
    ComputableInPolyTime (fun p : Sheet × ℕ => offset p.1 p.2) locateEnc encUnary := by
  have h := fst sheetEnc encUnary
  have i := snd sheetEnc encUnary
  have v := lefts_poly.comp h.snd'
  have k := (listGetDWithInput v i default).fst'.fst'
  have count := (length_list encNat).comp (flood_poly.comp ((links_poly.comp h).prod k))
  have l := (length_list encNat).comp h.snd'.snd'
  exact unary_add' (unary_add' l (unary_mul' count ((length_list rowTagEnc).comp v))) i

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.offset_poly
