import CloudCoverRepairs
import CloudCoverChannelsTime
import CloudCoverBasicLabelsTime
import CloudCoverChainTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial generation of paired direction identifiers and their
repair labels. The coordinate pair at the minimum is converted from
unary to binary before assigning its edge ID. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1550000
set_option maxRecDepth 8600

abbrev repairEnc := encPair pairEnc encNat
abbrev repairInputEnc := encPair pricesEnc rowsOfSides

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  Cable.tie contained indices Flex.minimum

theorem matchHeads_time :
    ComputableInPolyTime (fun p : (ℕ × Sides) × Pair => matchHeads p.1.1 p.1.2 p.2)
      (encPair slotInputEnc pairEnc) encBool := by
  have a := fst slotInputEnc pairEnc
  have b := snd slotInputEnc pairEnc
  have x := listGetD_binary (encA:=sidesCode) ([],[]) a.snd' b.fst'
  have y := listGetD_binary (encA:=sidesCode) ([],[]) a.snd' b.snd'
  exact bool_and' (contained_poly.comp (a.fst'.prod (x.fst'.prod y.snd')))
    (contained_poly.comp (a.fst'.prod (y.fst'.prod x.snd')))

theorem partners_time :
    ComputableInPolyTime (fun p : ℕ × Sides => partners p.1 p.2)
      slotInputEnc (encList pairEnc) :=
  filterWith matchHeads_time id' (indices_poly.comp
    ((length_list sidesCode).comp (snd encUnary rowsOfSides)))

theorem repair_time :
    ComputableInPolyTime (fun p : (MatrixInput × Sides) × Pair => repair p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair repairInputEnc pairEnc) repairEnc := by
  have a := fst repairInputEnc pairEnc
  have b := snd repairInputEnc pairEnc
  have x := listGetD_binary (encA:=sidesCode) ([],[]) a.snd' b.fst'
  have y := listGetD_binary (encA:=sidesCode) ([],[]) a.snd' b.snd'
  have e := minimum_poly.comp (a.fst'.prod (y.snd'.prod x.snd'))
  have tag := Cable.tie_poly.comp
    ((unary_to_binary.comp e.fst').prod (unary_to_binary.comp e.snd'))
  exact ((binary_add' b.fst' (const 1)).prod (binary_add' b.snd' (const 1))).prod
    (binary_add' tag (const 1))

theorem repairs_time :
    ComputableInPolyTime (fun p : MatrixInput × Sides => repairs p.1.1 p.1.2 p.2)
      repairInputEnc (encList repairEnc) :=
  mapWith repair_time id' (partners_time.comp
    ((fst pricesEnc rowsOfSides).fst'.prod (snd pricesEnc rowsOfSides)))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.repairs_time
