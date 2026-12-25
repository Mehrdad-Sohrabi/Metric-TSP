import CloudCoverSplit
import CloudCoverChannelsTime
import CloudCoverBasicLabelsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Computing both arm prices and all ticket labels in polynomial
time from the two pairs of physical arm endpoints. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1650000
set_option maxRecDepth 8300

abbrev voucherEnc := encPair encNat (encPair pairEnc pairEnc)
abbrev proposalEnc := encPair primarySlotEnc (encPair nodeCode (encPair voucherEnc voucherEnc))

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  Cable.tie matrixAt

theorem armPrice_time :
    ComputableInPolyTime (fun p : MatrixInput × Voucher => armPrice p.1 p.2)
      (encPair pricesEnc voucherEnc) encRat := by
  have h := fst pricesEnc voucherEnc
  have v := snd pricesEnc voucherEnc
  have p := (unary_to_binary.comp h.fst').prod h.snd'
  have x := matrixAt_time.comp (p.prod v.snd'.fst')
  have y := matrixAt_time.comp (p.prod v.snd'.snd')
  exact ComputableInPolyTime.ite (rat_le' x y) y x

theorem armOffer_time :
    ComputableInPolyTime (fun p : Cell × Voucher => armOffer p.1 p.2)
      (encPair nodeCode voucherEnc) armEnc := by
  have h := fst nodeCode voucherEnc
  have v := snd nodeCode voucherEnc
  have x := binary_add' (Cable.tie_poly.comp v.snd'.fst') (const 1)
  have y := binary_add' (Cable.tie_poly.comp v.snd'.snd') (const 1)
  exact (x.prod y).prod ((binary_add' v.fst' (const 1)).prod h)

attribute [local irreducible] armPrice armOffer

theorem splitBid_time :
    ComputableInPolyTime (fun p : MatrixInput × Proposal => splitBid p.1 p.2)
      (encPair pricesEnc proposalEnc) bidEnc := by
  have h := fst pricesEnc proposalEnc
  have w := snd pricesEnc proposalEnc
  have l := w.snd'.snd'.fst'
  have r := w.snd'.snd'.snd'
  have x := armPrice_time.comp (h.prod l)
  have y := armPrice_time.comp (h.prod r)
  have a := armOffer_time.comp (w.snd'.fst'.prod l)
  have b := armOffer_time.comp (w.snd'.fst'.prod r)
  have tag := (const (encOut:=encNat) 2).prod w.fst'.fst'
  have header := (const (encOut:=encNat) 0).prod (tag.prod w.fst'.snd')
  exact header.prod ((rat_mul' (const factor) (rat_add' y x)).prod (a.prod b))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.splitBid_time
