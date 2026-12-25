import CloudKeepBlueprint
import CloudKeepArmTime
import CloudKeepEntriesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial generation of the full split menu from recorded tree edges,
both directed channel tables and the retained family. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex SmallCut
set_option maxHeartbeats 100000
set_option maxRecDepth 8600

abbrev wallMenuEnc := encPair bookCode (encPair rowsOfSides nodesCode)
abbrev divisionEnc := encPair nodeCode sidesCode
abbrev armMatchEnc := encPair wallMenuEnc nodeCode
abbrev wallModelEnc := encPair wallMenuEnc (encList recordCode)

section
attribute [local irreducible] encPair encNat encList encUnary cuts equalCity

theorem divisions_poly :
    ComputableInPolyTime divisions recordCode (encList divisionEnc) := by
  have u := id' (encIn:=recordCode)
  have q := (fst nodeCode splitCode).prod (snd nodeCode splitCode).snd'
  have assembled := mapWith q u.fst' (cuts_poly.comp u.snd'.fst')
  exact assembled

theorem armAddresses_poly :
    ComputableInPolyTime (fun p : ℕ × Sides => armAddresses p.1 p.2)
      slotInputEnc (encList pairEnc) := by
  have rows := mapWith (id' (encIn:=pairEnc)) (snd encUnary encNat)
    (binary_range.comp (fst encUnary encNat))
  have assembled := flatMapWith rows (fst encUnary rowsOfSides)
    (binary_range.comp ((length_list sidesCode).comp (snd encUnary rowsOfSides)))
  exact assembled

theorem matching_poly :
    ComputableInPolyTime (fun p : (WallMenu × Cell) × Pair => matching p.1.1 p.1.2 p.2)
      (encPair armMatchEnc pairEnc) encBool := by
  have a := fst armMatchEnc pairEnc
  have b := snd armMatchEnc pairEnc
  have z := a.fst'.snd'
  have x := listGetD_binary (encA:=sidesCode) ([],[]) z.fst' b.fst'
  have y := listGetD_binary (encA:=nodeCode) [] z.snd' b.fst'
  have same := equalCity_poly.comp ((a.fst'.fst'.fst'.prod a.snd').prod x.fst')
  have assembled := bool_and' same (contains y b.snd')
  exact assembled

theorem reps_poly :
    ComputableInPolyTime (fun p : WallMenu × Cell => reps p.1 p.2)
      armMatchEnc (encList pairEnc) := by
  have z := fst wallMenuEnc nodeCode
  have assembled := filterWith matching_poly id' (armAddresses_poly.comp (z.fst'.fst'.prod z.snd'.fst'))
  exact assembled

attribute [local irreducible] reps ownerIndex

theorem designs_poly :
    ComputableInPolyTime (fun p : WallMenu × Division => designs p.1 p.2)
      (encPair wallMenuEnc divisionEnc) (encList blueprintEnc) := by
  have f := fst wallMenuEnc divisionEnc
  have e := snd wallMenuEnc divisionEnc
  have r := reps_poly.comp (f.prod e.fst')
  have o := ownerIndex_time.comp (f.fst'.prod e.fst')
  have pair := mapWith (id' (encIn:=armPairEnc)) (snd (encList pairEnc) pairEnc)
    (fst (encList pairEnc) pairEnc)
  have choices := flatMapWith pair r r
  have k := fst (encPair encNat sidesCode) armPairEnc
  have a := snd (encPair encNat sidesCode) armPairEnc
  have h := k.fst'.prod (a.fst'.snd'.prod a.snd'.snd')
  have t := k.snd'.prod (a.fst'.fst'.prod a.snd'.fst')
  have assembled := mapWith (h.prod t) (o.prod e.snd') choices
  exact assembled

theorem patterns_poly :
    ComputableInPolyTime (fun p : WallMenu × List Flex.Record =>
      patterns p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      wallModelEnc (encList blueprintEnc) := by
  have q := (ComputableInPolyTime.map divisions_poly).comp (snd wallMenuEnc (encList recordCode))
  have xs := (ComputableInPolyTime.flatten divisionEnc).comp q
  have assembled := flatMapWith designs_poly (fst wallMenuEnc (encList recordCode)) xs
  exact assembled

theorem enumerate_poly :
    ComputableInPolyTime (fun p : WallMenu × List Flex.Record =>
      enumerate p.1 p.2) wallModelEnc (encList armOutputEnc) := by
  have z := fst wallMenuEnc (encList recordCode)
  have assembled := arms_poly.comp ((z.fst'.fst'.prod z.snd'.fst').prod patterns_poly)
  exact assembled

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.enumerate_poly
