import CloudFlexStaticPre
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bounds for constructing the pre-exchange graphs -/
namespace Reservations.Paper.Cable.OldRows
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1550000
set_option maxRecDepth 9400

abbrev samplesCode := encList sampleCode
abbrev testsCode := encPair sampleCode indexCode
abbrev storeCode := encPair fullCode samplesCode
abbrev windowCode := encPair storeCode sampleCode
abbrev checkCode := encPair windowCode indexCode
abbrev orderCode := encPair fullCode (encPair nodeCode samplesCode)

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool

theorem hides_poly : ComputableInPolyTime
    (fun p : (Sample × Index) × Sample => hides p.1.1 p.1.2 p.2)
    (encPair testsCode sampleCode) encBool := by
  have t := fst testsCode sampleCode
  have h := snd testsCode sampleCode
  have i := t.fst'.fst'.fst'
  have j := h.fst'.fst'
  have level := decide_eq' j.snd' i.snd'
  have rank := bool_not.comp (binary_lt' j.fst' i.fst')
  have sides := h.snd'.fst'.fst'
  have u := hit_poly.comp (sides.fst'.prod t.snd')
  have v := hit_poly.comp (sides.snd'.prod t.snd')
  exact bool_and' rank (bool_and' level (bool_or' u v))

attribute [local irreducible] hides

theorem permitted_poly : ComputableInPolyTime
    (fun p : ((Vectors × List Sample) × Sample) × Index =>
      permitted p.1.1.1 p.1.1.2 p.1.2 p.2) checkCode encBool := by
  have h := fst windowCode indexCode
  have e := snd windowCode indexCode
  have neq := bool_not.comp (decide_eq' e.fst' e.snd')
  have cost := Receipt.price_poly.comp ((Receipt.tariff_poly.comp h.fst'.fst').prod e)
  have lt := rat_lt' cost h.snd'.fst'.snd'.fst'
  have bad := filterWith hides_poly (h.snd'.prod e) h.fst'.snd'
  exact bool_and' neq (bool_and' lt ((listIsEmpty' sampleCode).comp bad))

attribute [local irreducible] permitted

theorem prior_poly : ComputableInPolyTime
    (fun p : (Vectors × List Sample) × Sample => prior p.1.1 p.1.2 p.2)
    windowCode linksCode := by
  have all := binary_range.comp (fst storeCode sampleCode).fst'.fst'
  exact filterWith permitted_poly id' (Receipt.pairs_poly.comp (all.prod all))

theorem record_poly : ComputableInPolyTime
    (fun p : (Vectors × List Sample) × Sample => record p.1.1 p.1.2 p.2)
    windowCode lineCode := (snd storeCode sampleCode).prod prior_poly

theorem book_poly : ComputableInPolyTime
    (fun p : Vectors × City × List Sample => book p.1 p.2.1 p.2.2)
    orderCode ruleCode := by
  have v := fst fullCode (encPair nodeCode samplesCode)
  have h := snd fullCode (encPair nodeCode samplesCode)
  exact h.fst'.prod (mapWith record_poly (v.prod h.snd') h.snd')

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.book_poly

