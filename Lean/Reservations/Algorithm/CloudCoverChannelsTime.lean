import CloudCoverChannels
import CloudCoverLayersTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Runtime of deriving ownership and listing each eligible
primary in both orientations of every link. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

abbrev primarySlotEnc := encPair encNat pairEnc
abbrev slotInputEnc := encPair encUnary rowsOfSides
abbrev ownerInputEnc := encPair bookCode nodeCode

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  immediate distinctCells

theorem ownerTest_time :
    ComputableInPolyTime (fun p : ((ℕ × Cells) × Cell) × ℕ =>
      immediate p.1.1.1 p.1.1.2 ((distinctCells p.1.1.1 p.1.1.2).getD p.2 []) p.1.2)
      (encPair ownerInputEnc encNat) encBool := by
  have h := fst ownerInputEnc encNat
  have u := listGetD_binary (encA:=nodeCode) [] (distinctCells_poly.comp h.fst')
    (snd ownerInputEnc encNat)
  exact immediate_poly.comp ((h.fst'.prod u).prod h.snd')

theorem ownerIndex_time :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cell => ownerIndex p.1.1 p.1.2 p.2)
      ownerInputEnc encNat := by
  have v := distinctCells_poly.comp (fst bookCode nodeCode)
  have r := binary_range.comp ((length_list nodeCode).comp v)
  exact listGetDWithInput (filterWith ownerTest_time id' r) (const 0) 0

theorem enter_time :
    ComputableInPolyTime (fun p : Sides × PrimarySlot => enter p.1 p.2)
      (encPair rowsOfSides primarySlotEnc) encBool := by
  have u := fst rowsOfSides primarySlotEnc
  have v := snd rowsOfSides primarySlotEnc
  have s := listGetD_binary (encA:=sidesCode) ([],[]) u v.fst'
  exact bool_and' (contains s.fst' v.snd'.fst') (contains s.snd' v.snd'.snd')

theorem slotPairs_time :
    ComputableInPolyTime (fun p : ℕ × Sides => (List.range p.2.length).product (indices p.1))
      slotInputEnc (encList primarySlotEnc) := by
  have pair : ComputableInPolyTime (fun p : ℕ × Pair => p) primarySlotEnc primarySlotEnc := id'
  have block := mapWith pair (snd (encList pairEnc) encNat) (fst (encList pairEnc) encNat)
  have count := (length_list sidesCode).comp (snd encUnary rowsOfSides)
  exact flatMapWith block (indices_poly.comp (fst encUnary rowsOfSides)) (binary_range.comp count)

theorem slots_time :
    ComputableInPolyTime (fun p : ℕ × Sides => slots p.1 p.2)
      slotInputEnc (encList primarySlotEnc) :=
  filterWith enter_time (snd encUnary rowsOfSides) slotPairs_time

theorem directionList_time : ComputableInPolyTime directionList rowsOfSides addrEnc :=
  (ComputableInPolyTime.map (binary_add' (id' (encIn:=encNat)) (const 1))).comp
    (binary_range.comp (length_list sidesCode))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.slots_time
#print axioms Reservations.Paper.DirectedLP.ownerIndex_time
