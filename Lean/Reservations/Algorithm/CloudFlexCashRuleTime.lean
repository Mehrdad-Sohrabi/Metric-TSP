import CloudFlexCashRule
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit complexity for retained links and arbitrary repair menus -/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Flex Flex.Measure Cable MetricTSP SmallCut Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2150000
set_option maxRecDepth 11000

abbrev costCode := encPair tenderCode positionCode
abbrev feeCode := encPair tenderCode rowEnc
abbrev packCode := encPair tenderCode (encList rowEnc)
abbrev obligationCode := encPair tenderCode Basis.testCode
abbrev testVectorCode := encPair fullCode Basis.testCode

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary edgeEntry edgePairs
attribute [local irreducible] retained cap Pins.unseen hit

theorem baseFee_poly :
    ComputableInPolyTime (fun p : Tender × Index => baseFee p.1 p.2) costCode encRat := by
  have v := (fst tenderCode positionCode).fst'.fst'.fst'.fst'
  have a := snd tenderCode positionCode
  exact SmallCut.edge_poly v.fst' v.snd'.fst' a.fst' a.snd'

theorem premiumFee_poly :
    ComputableInPolyTime (fun p : Tender × Index => premiumFee p.1 p.2) costCode encRat := by
  have z := fst tenderCode positionCode
  have f := z.fst'.fst'.fst'
  have a := snd tenderCode positionCode
  have item := f.prod (const ([],[]) (encOut:=sidesCode))
  have t := item.prod (z.snd'.prod (const false (encOut:=encBool)))
  exact rat_mul' f.snd' (retained_poly.comp (t.prod a))

attribute [local irreducible] baseFee premiumFee

theorem retainedFee_poly :
    ComputableInPolyTime (fun p : Tender × Row => retainedFee p.1 p.2) feeCode encRat := by
  have r := snd tenderCode rowEnc
  have t := (fst tenderCode rowEnc).prod r.fst'.snd'
  exact ite' (rat_lt' r.snd'.snd' (const cap)) (premiumFee_poly.comp t) (const 0)

theorem keptFee_poly :
    ComputableInPolyTime (fun p : Tender × Row => keptFee p.1 p.2) feeCode encRat := by
  have t := (fst tenderCode rowEnc).prod (snd tenderCode rowEnc).fst'.snd'
  exact rat_add' (baseFee_poly.comp t) retainedFee_poly

attribute [local irreducible] keptFee retainedFee

theorem keep_poly :
    ComputableInPolyTime (fun p : Tender × List Row => keep p.1 p.2)
      packCode (encPair linksCode encRat) := by
  have a := (snd encBool rowEnc).fst'.snd'
  have pair := (unary_to_binary.comp a.fst').prod (unary_to_binary.comp a.snd')
  have D := snd tenderCode (encList rowEnc)
  have cost := rationalSum_poly.comp (mapWith keptFee_poly (fst tenderCode (encList rowEnc)) D)
  exact (mapWith pair (const true) D).prod cost

theorem cappedIndex_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedIndex p.1 p.2)
      (encPair encUnary encNat) encUnary :=
  (length_list encNat).comp (filterWith (binary_lt' (snd encNat encNat) (fst encNat encNat))
    (snd encUnary encNat) (binary_range.comp (fst encUnary encNat)))

theorem toPosition_poly :
    ComputableInPolyTime (fun p : ℕ × Index => toPosition p.1 p.2)
      (encPair encUnary indexCode) positionCode := by
  have n := fst encUnary indexCode
  have a := snd encUnary indexCode
  exact (cappedIndex_poly.comp (n.prod a.fst')).prod (cappedIndex_poly.comp (n.prod a.snd'))

theorem testPart_poly :
    ComputableInPolyTime (fun p : (Vectors × Cable.Source) × Index =>
      testPart p.1.1 p.1.2 p.2) (encPair testVectorCode positionCode) encRat := by
  have p := fst testVectorCode positionCode
  have e := snd testVectorCode positionCode
  have x := SmallCut.edge_poly p.fst'.fst' p.fst'.snd'.snd' e.fst' e.snd'
  have a := (unary_to_binary.comp e.fst').prod (unary_to_binary.comp e.snd')
  have test := hit_poly.comp (p.snd'.snd'.fst'.prod a)
  exact ite' (bool_and' test (Pins.unseen_poly.comp (p.snd'.snd'.snd'.prod a))) x (const 0)

attribute [local irreducible] testPart toPosition

theorem testMass_poly :
    ComputableInPolyTime (fun p : Vectors × Cable.Source => testMass p.1 p.2)
      testVectorCode encRat :=
  rationalSum_poly.comp (mapWith testPart_poly id'
    (SmallCut.pairs_poly.comp (fst fullCode Basis.testCode).fst'))

theorem testFee_poly :
    ComputableInPolyTime (fun p : Tender × Cable.Source => testFee p.1 p.2)
      obligationCode encRat := by
  have z := fst tenderCode Basis.testCode
  have r := snd tenderCode Basis.testCode
  have v := z.fst'.fst'.fst'.fst'
  have b := toPosition_poly.comp (v.fst'.prod r.fst')
  exact rat_mul' (baseFee_poly.comp (z.prod b)) (testMass_poly.comp (v.prod r))

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.keep_poly
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.testFee_poly

