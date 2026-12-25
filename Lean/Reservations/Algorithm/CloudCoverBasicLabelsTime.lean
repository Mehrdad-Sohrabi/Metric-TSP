import CloudCoverBasicLabels
import CloudCoverOffersTime
import CloudCoverZeroTime
import CloudJointMachineTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for every extra and its physical label. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1550000
set_option maxRecDepth 8050

abbrev pricesEnc := encPair encUnary ratListEnc
abbrev twinEnc := encPair pricesEnc encNat
abbrev fixedEnc := encPair headerEnc (encPair encRat encNat)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  Cable.tie matrixAt

theorem ordinaryBid_time :
    ComputableInPolyTime (fun p : Header × ℚ × ℕ => ordinaryBid p.1 p.2.1 p.2.2)
      fixedEnc bidEnc := by
  have hh := fst headerEnc (encPair encRat encNat)
  have h := snd headerEnc (encPair encRat encNat)
  have one := ((const (0:ℕ) (encOut:=encNat)).prod h.snd').prod
    (const (0,[]) (encOut:=encPair encNat nodeCode))
  exact hh.prod ((rat_mul' (const factor) h.fst').prod (one.prod (const (blank 0))))

theorem twinCity_time :
    ComputableInPolyTime (fun p : Pair × ℕ => twinCity p.1.1 p.1.2 p.2)
      (encPair pairEnc encNat) encNat :=
  let a := fst pairEnc encNat
  let i := snd pairEnc encNat
  ComputableInPolyTime.ite (beq i a.fst') a.snd' i

attribute [local irreducible] twinCity ordinaryBid

theorem extraBid_time :
    ComputableInPolyTime (fun p : (MatrixInput × ℕ) × Pair => extraBid p.1.1 p.1.2 p.2)
      (encPair twinEnc pairEnc) bidEnc := by
  have h := fst twinEnc pairEnc
  have q := snd twinEnc pairEnc
  have n := unary_to_binary.comp h.fst'.fst'
  have src := n.prod h.snd'
  have x := twinCity_time.comp (src.prod q.fst')
  have y := twinCity_time.comp (src.prod q.snd')
  have loop := beq x y
  have id := binary_add' (Cable.tie_poly.comp (x.prod y)) (const 1)
  have value := matrixAt_time.comp ((n.prod h.fst'.snd').prod (x.prod y))
  have header := (const (0:ℕ) (encOut:=encNat)).prod
    ((const (0,0) (encOut:=pairEnc)).prod q)
  exact ordinaryBid_time.comp (header.prod
    ((ComputableInPolyTime.ite loop (const 0) value).prod
      (ComputableInPolyTime.ite loop (const 0) id)))

attribute [local irreducible] extraBid

theorem extras_time :
    ComputableInPolyTime (fun p : MatrixInput × ℕ => extras p.1 p.2)
      twinEnc sheetEnc :=
  mapWith extraBid_time id' (indices_poly.comp
    (unary_add' (fst pricesEnc encNat).fst' (const 1)))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.extras_time
