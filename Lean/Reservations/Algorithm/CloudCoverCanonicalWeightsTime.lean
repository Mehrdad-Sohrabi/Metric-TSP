import CloudCoverCanonicalWeights
import CloudCoverCanonicalOwnersTime
import CloudCoverZeroTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The signed totals use binary rational arithmetic and one
summand per printed occurrence. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

abbrev priceOnEnc := encPair signEnc nodeCode
abbrev rowSumEnc := encPair priceOnEnc rowTagEnc
abbrev extraSumEnc := encPair priceOnEnc encUnary

section
attribute [local irreducible] encUnary encNat encIntBin encRat encList encPair form paired plant
  mate loose leftRows matrixAt coordinates

theorem sheet_poly : ComputableInPolyTime sheet signEnc sheetEnc :=
  (fst pricesEnc groupedEnc).fst'.prod (snd pricesEnc groupedEnc)

theorem coin_poly :
    ComputableInPolyTime (fun p : Source × ℕ => coin p.1 p.2)
      (encPair signEnc encNat) encRat := by
  have x := (fst signEnc encNat).fst'
  have c := coordinates_time.comp (x.fst'.prod (snd signEnc encNat))
  exact matrixAt_time.comp (((unary_to_binary.comp x.fst').prod x.snd').prod c)

attribute [local irreducible] sheet coin

theorem markTerm_poly :
    ComputableInPolyTime (fun p : (Source × Bits) × LinkedRow => markTerm p.1.1 p.1.2 p.2)
      rowSumEnc encRat := by
  have x := fst priceOnEnc rowTagEnc
  have v := snd priceOnEnc rowTagEnc
  have test := beq (paired_poly.comp ((sheet_poly.comp x.fst').prod v)) x.snd'
  exact ComputableInPolyTime.ite test (coin_poly.comp (x.fst'.prod v.snd'.snd')) (const 0)

theorem leftTerm_poly :
    ComputableInPolyTime (fun p : (Source × Bits) × LinkedRow => leftTerm p.1.1 p.1.2 p.2)
      rowSumEnc encRat := by
  have x := fst priceOnEnc rowTagEnc
  have v := snd priceOnEnc rowTagEnc
  have w := plant_poly.comp (x.fst'.fst'.fst'.prod v)
  have test := beq (form_poly.comp ((sheet_poly.comp x.fst').prod w)) x.snd'
  have c := coin_poly.comp (x.fst'.prod v.snd'.fst'.fst')
  have d := coin_poly.comp (x.fst'.prod v.snd'.snd')
  exact ComputableInPolyTime.ite test (rat_sub' c d) (const 0)

theorem rightTerm_poly :
    ComputableInPolyTime (fun p : (Source × Bits) × LinkedRow => rightTerm p.1.1 p.1.2 p.2)
      rowSumEnc encRat := by
  have x := fst priceOnEnc rowTagEnc
  have v := snd priceOnEnc rowTagEnc
  have w := mate_poly.comp (x.fst'.fst'.fst'.prod v)
  have test := beq (form_poly.comp ((sheet_poly.comp x.fst').prod w)) x.snd'
  have c := coin_poly.comp (x.fst'.prod v.snd'.fst'.snd')
  have d := coin_poly.comp (x.fst'.prod v.snd'.snd')
  exact ComputableInPolyTime.ite test (rat_sub' c d) (const 0)

theorem extraTerm_poly :
    ComputableInPolyTime (fun p : (Source × Bits) × ℕ => extraTerm p.1.1 p.1.2 p.2)
      extraSumEnc encRat := by
  have x := fst priceOnEnc encUnary
  have i := snd priceOnEnc encUnary
  have s := sheet_poly.comp x.fst'
  have w := loose_poly.comp (s.prod i)
  have test := beq (form_poly.comp (s.prod w)) x.snd'
  have c := coin_poly.comp (x.fst'.prod (listGetDWithInput x.fst'.snd'.snd' i 0))
  exact ComputableInPolyTime.ite test c (const 0)

attribute [local irreducible] markTerm leftTerm rightTerm extraTerm

theorem aggregate_poly :
    ComputableInPolyTime (fun p : Source × Bits => aggregate p.1 p.2) priceOnEnc encRat := by
  have v := (fst signEnc nodeCode).snd'
  have rows := lefts_poly.comp v
  have extras := range.comp ((length_list encNat).comp v.snd')
  have a := rationalSum_poly.comp (mapWith markTerm_poly id' rows)
  have b := rationalSum_poly.comp (mapWith leftTerm_poly id' rows)
  have c := rationalSum_poly.comp (mapWith rightTerm_poly id' rows)
  have d := rationalSum_poly.comp (mapWith extraTerm_poly id' extras)
  exact rat_sub' (rat_sub' (rat_sub' a b) c) d

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.aggregate_poly
