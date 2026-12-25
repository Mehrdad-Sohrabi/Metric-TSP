import CloudCoverCanonicalWires
import CloudCoverCanonicalFloodTime
import CloudCoverEdgesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial computation of the sheet of edge occurrences and
the separation tests. Positions are unary, edge labels are binary. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

abbrev wireEnc := encPair encNat pairEnc
abbrev wiresEnc := encList wireEnc
abbrev sheetEnc := encPair encUnary groupedEnc
abbrev branchEnc := encPair encUnary rowTagEnc
abbrev locateEnc := encPair sheetEnc encUnary
abbrev removeEnc := encPair sheetEnc wireEnc
abbrev crossEnc := encPair removeEnc wireEnc

section
attribute [local irreducible] encUnary encNat encList encPair coordinates flood

theorem lefts_poly : ComputableInPolyTime leftRows groupedEnc (encList rowTagEnc) := by
  have h := (snd encBool rowTagEnc).fst'
  exact filterWith (binary_lt' h.fst' h.snd') (const true)
    (fst (encList rowTagEnc) nodeCode)

theorem primary_poly : ComputableInPolyTime primary encNat encNat :=
  binary_mul' (const 2) id'

theorem other_poly : ComputableInPolyTime other encNat encNat :=
  binary_add' (binary_mul' (const 2) id') (const 1)

attribute [local irreducible] primary other leftRows

theorem plant_poly :
    ComputableInPolyTime (fun p : ℕ × LinkedRow => plant p.1 p.2) branchEnc wireEnc := by
  have r := snd encUnary rowTagEnc
  have a := (fst encUnary rowTagEnc).prod r.snd'.fst'.fst'
  exact (primary_poly.comp r.fst'.fst').prod (coordinates_time.comp a)

theorem mate_poly :
    ComputableInPolyTime (fun p : ℕ × LinkedRow => mate p.1 p.2) branchEnc wireEnc := by
  have r := snd encUnary rowTagEnc
  have a := (fst encUnary rowTagEnc).prod r.snd'.fst'.snd'
  exact (primary_poly.comp r.fst'.snd').prod (coordinates_time.comp a)

theorem loose_poly :
    ComputableInPolyTime (fun p : Sheet × ℕ => loose p.1 p.2) locateEnc wireEnc := by
  have s := fst sheetEnc encUnary
  have i := snd sheetEnc encUnary
  have q := listGetDWithInput s.snd'.snd' i 0
  exact (other_poly.comp (unary_to_binary.comp i)).prod (coordinates_time.comp (s.fst'.prod q))

attribute [local irreducible] plant mate loose

theorem trees_poly : ComputableInPolyTime trees sheetEnc wiresEnc := by
  have n := fst encUnary groupedEnc
  have a := mapWith plant_poly n (lefts_poly.comp (snd encUnary groupedEnc))
  exact (cons wireEnc).comp (((const 0).prod ((const 0).prod (unary_to_binary.comp n))).prod a)

theorem chords_poly : ComputableInPolyTime chords sheetEnc wiresEnc := by
  have q := snd encUnary groupedEnc
  have a := mapWith mate_poly (fst encUnary groupedEnc) (lefts_poly.comp q)
  have b := mapWith loose_poly id' (range.comp ((length_list encNat).comp q.snd'))
  exact (listAppend wireEnc).comp (a.prod b)

theorem arcs_poly : ComputableInPolyTime arcs wireEnc linksCode := by
  have e := snd encNat pairEnc
  have r := (cons pairEnc).comp ((e.snd'.prod e.fst').prod (const []))
  exact (cons pairEnc).comp (e.prod r)

attribute [local irreducible] trees chords arcs

theorem omitTree_poly :
    ComputableInPolyTime (fun p : Sheet × Wire => omitTree p.1 p.2) removeEnc graphCode := by
  have s := fst sheetEnc wireEnc
  have n := binary_range.comp (unary_add' s.fst' (const 1))
  have t := bool_not.comp (beq (snd wireEnc wireEnc).fst' (fst wireEnc wireEnc).fst')
  have r := filterWith t (snd sheetEnc wireEnc) (trees_poly.comp s)
  exact n.prod (flatMapWith (arcs_poly.comp (snd encBool wireEnc)) (const true) r)

attribute [local irreducible] omitTree

theorem crosses_poly :
    ComputableInPolyTime (fun p : (Sheet × Wire) × Wire => crosses p.1.1 p.1.2 p.2)
      crossEnc encBool := by
  have v := fst removeEnc wireEnc
  have a := (snd removeEnc wireEnc).snd'
  have l := flood_poly.comp ((omitTree_poly.comp v).prod v.snd'.snd'.fst')
  exact bool_xor.comp ((contains l a.fst').prod (contains l a.snd'))

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.crosses_poly
