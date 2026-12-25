import CloudCoverLayers
import CloudCoverProjectTime
import CloudKeepEdgeTime
import CloudFlexAtlasTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial-time construction of child lists and virtual graph
from the retained city cells and the list of directed head pairs. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

open Flex

abbrev layerArg := encPair (encPair encUnary encNat) treeCode

section
attribute [local irreducible] encUnary encNat encBool encPair encList distinctCells
  localLink edgeTable immediate

theorem atoms_time : ComputableInPolyTime (fun p : ℕ × Cell => atoms p.1 p.2)
    (encPair encUnary nodeCode) nodeCode :=
  filterWith (contains (fst nodeCode encNat) (snd nodeCode encNat))
    (snd encUnary nodeCode) (binary_range.comp (fst encUnary nodeCode))

attribute [local irreducible] atoms

theorem layer_time :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Tree => layerOf p.1.1 p.1.2 p.2)
      layerArg layerEnc := by
  have hb := fst (encPair encUnary encNat) treeCode
  have ht := snd (encPair encUnary encNat) treeCode
  have hc := fst bookCode encNat
  have hi := snd bookCode encNat
  have hq := listGetD_binary (encA:=nodeCode) [] hc.snd' hi
  have field := (binary_add' hi (const 1)).prod (atoms_time.comp (hc.fst'.prod hq))
  have kids := mapWith field (hb.fst'.prod ht.fst')
    (binary_range.comp ((length_list nodeCode).comp ht.fst'))
  have both := (binary_add' (fst encNat encNat) (const 1)).prod
    (binary_add' (snd encNat encNat) (const 1))
  exact hb.snd'.prod (kids.prod ((ComputableInPolyTime.map both).comp ht.snd'))

attribute [local irreducible] layerOf

theorem zone_time :
    ComputableInPolyTime (fun p : ((ℕ × Cells) × Sides) × ℕ =>
        zone p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair edgeInputCode encNat) layerEnc := by
  have hv := fst edgeInputCode encNat
  have hi := snd edgeInputCode encNat
  have hU := listGetD_binary (encA:=nodeCode) [] (distinctCells_poly.comp hv.fst') hi
  have hk := filterWith immediate_poly (hv.fst'.prod hU) hv.fst'.snd'
  have ht := edgeTable_poly.comp ((hv.fst'.fst'.prod hk).prod hv.snd')
  exact layer_time.comp ((hv.fst'.fst'.prod hi).prod ht)

attribute [local irreducible] zone

theorem layers_time :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Sides => layers p.1.1 p.1.2 p.2)
      edgeInputCode (encList layerEnc) :=
  mapWith zone_time id'
    (binary_range.comp ((length_list nodeCode).comp
      (distinctCells_poly.comp (fst bookCode rowsOfSides))))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.layers_time
