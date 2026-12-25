import CloudWallPrefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of a lower-prefix query -/
namespace Reservations.Paper.Cable.OldRows
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1550000
set_option maxRecDepth 9400

abbrev queryCode := encPair windowCode encRat

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool

theorem blocks_poly : ComputableInPolyTime
    (fun p : (Sample × Index) × Sample => blocks p.1.1 p.1.2 p.2)
    (encPair testsCode sampleCode) encBool := by
  have t := fst testsCode sampleCode
  have h := snd testsCode sampleCode
  have level := decide_eq' h.fst'.fst'.snd' t.fst'.fst'.fst'.snd'
  have sides := h.snd'.fst'.fst'
  have u := hit_poly.comp (sides.fst'.prod t.snd')
  have v := hit_poly.comp (sides.snd'.prod t.snd')
  exact bool_and' level (bool_or' u v)

attribute [local irreducible] blocks

theorem opens_poly : ComputableInPolyTime
    (fun p : (((Vectors × List Sample) × Sample) × ℚ) × Index =>
      opens p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encPair queryCode indexCode) encBool := by
  have h := fst queryCode indexCode
  have e := snd queryCode indexCode
  have neq := bool_not.comp (decide_eq' e.fst' e.snd')
  have cost := Receipt.price_poly.comp ((Receipt.tariff_poly.comp h.fst'.fst'.fst').prod e)
  have lt := rat_lt' cost h.snd'
  have bad := filterWith blocks_poly (h.fst'.snd'.prod e) h.fst'.fst'.snd'
  exact bool_and' neq (bool_and' lt ((listIsEmpty' sampleCode).comp bad))

attribute [local irreducible] opens

theorem lower_poly : ComputableInPolyTime
    (fun p : ((Vectors × List Sample) × Sample) × ℚ =>
      lower p.1.1.1 p.1.1.2 p.1.2 p.2)
    queryCode linksCode := by
  have all := binary_range.comp (fst windowCode encRat).fst'.fst'.fst'
  exact filterWith opens_poly id' (Receipt.pairs_poly.comp (all.prod all))
end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.lower_poly
