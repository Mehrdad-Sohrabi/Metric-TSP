import CloudWallStage
import CloudWallBalanceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Runtime for all edge and reservation charges -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 9300

abbrev tariffCode := encPair samplesCode sampleCode
abbrev bandCode := encPair tariffCode Due.pricesCode
abbrev accountCode := encPair (encPair tariffCode encRat) (encPair linksCode fullCode)
abbrev lineInputCode := encPair accountCode Flex.positionCode
abbrev tableQueryCode := encPair fullCode (encPair sampleCode encRat)

section
attribute [local irreducible] encPair encNat encUnary encList encRat blocks

theorem later_poly : ComputableInPolyTime
    (fun p : (Sample × Index) × Sample => later p.1.1 p.1.2 p.2)
    (encPair testsCode sampleCode) encBool := by
  have left := (fst testsCode sampleCode).fst'.fst'.fst'.fst'
  have right := (snd testsCode sampleCode).fst'.fst'.fst'
  exact bool_and' (binary_lt' left right) blocks_poly

attribute [local irreducible] later

theorem chargedHere_poly :
    ComputableInPolyTime (fun p : ((List Sample × Sample) × ℚ × ℚ) × Index =>
      chargedHere p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair bandCode indexCode) encBool := by
  have h := fst bandCode indexCode
  have s := h.fst'.snd'
  have price := h.snd'.fst'
  have cost := h.snd'.snd'
  have t := s.prod (snd bandCode indexCode)
  have low := bool_and' (rat_le' price cost) (rat_lt' cost s.fst'.snd'.fst')
  have tested := bool_and' low (blocks_poly.comp (t.prod s))
  have blocked := filterWith later_poly t h.fst'.fst'
  exact bool_and' tested ((listIsEmpty' sampleCode).comp blocked)

attribute [local irreducible] chargedHere Due.bill

theorem lineBill_poly :
    ComputableInPolyTime (fun p : (((List Sample × Sample) × ℚ) × Rows × Vectors) × Index =>
      lineBill p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      lineInputCode encRat := by
  have m := fst accountCode Flex.positionCode
  have v := m.snd'.snd'
  have e := snd accountCode Flex.positionCode
  have k := (unary_to_binary.comp e.fst').prod (unary_to_binary.comp e.snd')
  have a := SmallCut.edge_poly v.fst' v.snd'.fst' e.fst' e.snd'
  have y := SmallCut.edge_poly v.fst' v.snd'.snd' e.fst' e.snd'
  have prices := m.fst'.snd'.prod a
  have hit := chargedHere_poly.comp ((m.fst'.fst'.prod prices).prod k)
  have b := Due.bill_poly.comp (prices.prod (y.prod (contains m.snd'.fst' k)))
  exact ComputableInPolyTime.ite hit b (const 0)

attribute [local irreducible] lineBill

theorem surplus_poly :
    ComputableInPolyTime (fun p : ((List Sample × Sample) × ℚ) × Rows × Vectors =>
      surplus p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      accountCode encRat := by
  have v := (id' (encIn:=accountCode)).snd'.snd'
  exact rationalSum_poly.comp (mapWith lineBill_poly id' (SmallCut.pairs_poly.comp v.fst'))

theorem quotation_poly :
    ComputableInPolyTime (fun p : Vectors × Sample × ℚ => quotation p.1 p.2.1 p.2.2)
      tableQueryCode Due.fourCode := by
  have p := id' (encIn:=tableQueryCode)
  have t := Receipt.tariff_poly.comp p.fst'
  have k := p.snd'.fst'.snd'.snd'
  have a := Receipt.price_poly.comp (t.prod k.fst')
  have b := Receipt.price_poly.comp (t.prod k.snd'.fst')
  have u := Receipt.price_poly.comp (t.prod k.snd'.snd')
  exact p.snd'.snd'.prod (a.prod (b.prod u))
end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.surplus_poly
#print axioms Reservations.Paper.Cable.OldRows.quotation_poly
