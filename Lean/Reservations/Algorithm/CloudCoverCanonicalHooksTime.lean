import CloudCoverCanonicalHooks
import CloudCoverCanonicalOffsetsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All coordinate calculations run on unary addresses. The returned
list of set bits uses binary labels, matching the sampler. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

abbrev hookEnc := encPair encUnary wireEnc
abbrev hooksEnc := encList hookEnc
abbrev maskEnc := encPair removeEnc encNat
abbrev unaryList := encList encUnary

section
attribute [local irreducible] encUnary encNat encList encPair coordinates flood trees
  chords primary other plant mate loose omitTree crosses leftRows touches forward links offset

theorem full_poly : ComputableInPolyTime full sheetEnc wiresEnc :=
  (listAppend wireEnc).comp (trees_poly.prod chords_poly)

theorem hooked_poly :
    ComputableInPolyTime (fun p : Sheet × ℕ => hooked p.1 p.2) locateEnc hookEnc := by
  have h := fst sheetEnc encUnary
  have i := snd sheetEnc encUnary
  have u := listGetDWithInput (lefts_poly.comp h.snd') i default
  exact offset_poly.prod (mate_poly.comp (h.fst'.prod u))

theorem added_poly :
    ComputableInPolyTime (fun p : Sheet × ℕ => added p.1 p.2) locateEnc hookEnc :=
  (snd sheetEnc encUnary).prod loose_poly

attribute [local irreducible] hooked added

theorem hooks_poly : ComputableInPolyTime hooks sheetEnc hooksEnc := by
  have r := snd encUnary groupedEnc
  have a := range.comp ((length_list rowTagEnc).comp (lefts_poly.comp r))
  have b := range.comp ((length_list encNat).comp r.snd')
  exact (listAppend hookEnc).comp ((mapWith hooked_poly id' a).prod (mapWith added_poly id' b))

theorem maxima_poly : ComputableInPolyTime maxima unaryList unaryList := by
  have lt := unary_lt' (fst encUnary encUnary) (snd encUnary encUnary)
  have t := bool_not.comp (anyWith lt (snd unaryList encUnary) (fst unaryList encUnary))
  exact filterWith t id' id'

attribute [local irreducible] hooks maxima

theorem width_poly : ComputableInPolyTime width sheetEnc encUnary := by
  have a := mapWith (snd encBool hookEnc).fst' (const true) hooks_poly
  exact unary_add' (listHeadDWithInput (maxima_poly.comp a) (const 0)) (const 1)

theorem cell_poly :
    ComputableInPolyTime (fun p : (Sheet × Wire) × Wire => cell p.1.1 p.1.2 p.2)
      crossEnc encBool := by
  have p := fst removeEnc wireEnc
  have t := contains (trees_poly.comp p.fst') p.snd'
  exact ComputableInPolyTime.ite t crosses_poly (beq (snd removeEnc wireEnc).fst' p.snd'.fst')

attribute [local irreducible] width cell

theorem bitAt_poly :
    ComputableInPolyTime (fun p : (Sheet × Wire) × ℕ => bitAt p.1.1 p.1.2 p.2)
      maskEnc encBool := by
  have a := fst maskEnc hookEnc
  have b := snd maskEnc hookEnc
  have t := beq (unary_to_binary.comp b.fst') a.snd'
  have r := cell_poly.comp (a.fst'.prod b.snd')
  have l := hooks_poly.comp (fst removeEnc encNat).fst'
  exact anyWith (bool_and' t r) id' l

attribute [local irreducible] bitAt

theorem form_poly :
    ComputableInPolyTime (fun p : Sheet × Wire => form p.1 p.2) removeEnc nodeCode :=
  filterWith bitAt_poly id' (binary_range.comp (width_poly.comp (fst sheetEnc wireEnc)))

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.form_poly
