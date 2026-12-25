import CloudCoverOrdinary
import CloudCoverChannelsTime
import CloudCoverBasicLabelsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial compilation of every ordinary column of the
threshold offer. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1450000
set_option maxRecDepth 8100

abbrev primaryInputEnc := encPair pricesEnc (encPair nodesCode rowsOfSides)
abbrev ordinaryInputEnc := encPair twinEnc (encPair nodesCode rowsOfSides)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  Cable.tie matrixAt ownerIndex ordinaryBid slots

theorem primaryBid_time :
    ComputableInPolyTime
      (fun p : (MatrixInput × Cells × Sides) × PrimarySlot =>
       primaryBid p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair primaryInputEnc primarySlotEnc) bidEnc := by
  have h := fst primaryInputEnc primarySlotEnc
  have v := snd primaryInputEnc primarySlotEnc
  have s := listGetD_binary (encA:=sidesCode) ([],[]) h.snd'.snd' v.fst'
  have owner := ownerIndex_time.comp ((h.fst'.fst'.prod h.snd'.fst').prod s.fst')
  have tag := (const (encOut:=encNat) 1).prod owner
  have code := binary_add' v.fst' (const 1)
  have header := code.prod (tag.prod v.snd')
  have cost := matrixAt_time.comp (((unary_to_binary.comp h.fst'.fst').prod h.fst'.snd').prod v.snd')
  have label := binary_add' (Cable.tie_poly.comp v.snd') (const 1)
  exact ordinaryBid_time.comp (header.prod (cost.prod label))

attribute [local irreducible] primaryBid

theorem primaries_time :
    ComputableInPolyTime (fun p : MatrixInput × Cells × Sides => primaries p.1 p.2.1 p.2.2)
      primaryInputEnc sheetEnc := by
  have p := fst pricesEnc (encPair nodesCode rowsOfSides)
  have k := snd pricesEnc (encPair nodesCode rowsOfSides)
  exact mapWith primaryBid_time id' (slots_time.comp (p.fst'.prod k.snd'))

attribute [local irreducible] primaries extras

theorem ordinary_time :
    ComputableInPolyTime (fun p : (MatrixInput × ℕ) × Cells × Sides =>
      ordinary p.1.1 p.1.2 p.2.1 p.2.2) ordinaryInputEnc sheetEnc := by
  have p := fst twinEnc (encPair nodesCode rowsOfSides)
  have k := snd twinEnc (encPair nodesCode rowsOfSides)
  exact (listAppend bidEnc).comp
    ((primaries_time.comp (p.fst'.prod k)).prod (extras_time.comp p))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.ordinary_time
