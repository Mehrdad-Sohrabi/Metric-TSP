import CloudKeepEdges
import CloudFlexPoleTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for reading child trees from the link list -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1700000

abbrev bookCode := encPair encUnary nodesCode
abbrev rowsOfSides := encList sidesCode
abbrev edgeInputCode := encPair bookCode rowsOfSides

section
attribute [local irreducible] encUnary encRat encNat encList encPair equalCity

theorem pushCell_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cell => pushCell p.1.1 p.1.2 p.2)
      (encPair bookCode nodeCode) nodesCode := by
  have p := fst bookCode nodeCode
  have q := snd bookCode nodeCode
  have hit := filterWith equalCity_poly (p.fst'.prod q) p.snd'
  exact ComputableInPolyTime.ite ((listIsEmpty' nodeCode).comp hit)
    ((ComputableInPolyTime.cons nodeCode).comp (q.prod p.snd')) p.snd'

theorem distinctCells_poly :
    ComputableInPolyTime (fun p : ℕ × Cells => distinctCells p.1 p.2) bookCode nodesCode := by
  have xs := snd encUnary nodesCode
  refine foldlWith_of_bounded_growth (step:=pushCell)
    (fst encUnary nodesCode) xs (const []) pushCell_poly xs.polyBounded_length ?_
  intro p state q hq
  unfold pushCell
  split
  · have hle := length_encList_sublist nodeCode (List.singleton_sublist.mpr hq)
    simp only [nodesCode,encList_cons,List.length_append,length_frame,encList_nil,
      List.length_nil] at hle ⊢
    omega
  exact Nat.le_add_right _ _

theorem indices_poly : ComputableInPolyTime indices encUnary linksCode := by
  have pair : ComputableInPolyTime (fun p : ℕ × ℕ => p) indexCode indexCode := id'
  have rows := mapWith pair (snd encUnary encNat) (binary_range.comp (fst encUnary encNat))
  exact flatMapWith rows id' binary_range

theorem matchesSide_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell × Cell) × Cell × Cell =>
      matchesSide p.1.1 p.1.2 p.2) (encPair (encPair encUnary sidesCode) sidesCode) encBool := by
  have p := fst (encPair encUnary sidesCode) sidesCode
  have q := snd (encPair encUnary sidesCode) sidesCode
  exact bool_and' (equalCity_poly.comp ((p.fst'.prod q.fst').prod p.snd'.fst'))
    (equalCity_poly.comp ((p.fst'.prod q.snd').prod p.snd'.snd'))

attribute [local irreducible] matchesSide indices distinctCells

theorem localLink_poly :
    ComputableInPolyTime (fun p : ((ℕ × Cells) × Sides) × Index =>
      localLink p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair edgeInputCode indexCode) encBool := by
  have p := fst edgeInputCode indexCode
  have q := snd edgeInputCode indexCode
  have u := listGetD_binary (encA:=nodeCode) [] p.fst'.snd' q.fst'
  have v := listGetD_binary (encA:=nodeCode) [] p.fst'.snd' q.snd'
  have hit := filterWith matchesSide_poly (p.fst'.fst'.prod (u.prod v)) p.snd'
  exact bool_not.comp ((listIsEmpty' sidesCode).comp hit)

attribute [local irreducible] localLink

theorem edgeTable_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Sides => edgeTable p.1.1 p.1.2 p.2)
      edgeInputCode treeCode := by
  have p := fst bookCode rowsOfSides
  have a := distinctCells_poly.comp p
  have pairs := indices_poly.comp ((length_list nodeCode).comp a)
  exact a.prod (filterWith localLink_poly
    ((p.fst'.prod a).prod (snd bookCode rowsOfSides)) pairs)

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.edgeTable_poly
