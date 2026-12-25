import CloudFlexAtlas
import CloudFlexChoiceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Time certificate for child lists by successive inclusion tests
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 480000

abbrev familyCode := encPair encUnary nodesCode
abbrev upperCode := encPair familyCode nodeCode
abbrev immediateCode := encPair upperCode nodeCode
abbrev twoCellsCode := encPair inclusionCode nodeCode

section
attribute [local irreducible] encPair encList encUnary encNat contained

theorem properly_poly : ComputableInPolyTime
    (fun p : (ℕ × Cell) × Cell => properly p.1.1 p.1.2 p.2)
    twoCellsCode encBool := by
  have hp := fst inclusionCode nodeCode
  have hq := snd inclusionCode nodeCode
  exact bool_and' fit_poly (bool_not.comp (fit_poly.comp ((hp.fst'.prod hq).prod hp.snd')))

attribute [local irreducible] properly

theorem immediate_poly : ComputableInPolyTime
    (fun p : ((ℕ × Cells) × Cell) × Cell => immediate p.1.1.1 p.1.1.2 p.1.2 p.2)
    immediateCode encBool := by
  have hh := fst twoCellsCode nodeCode
  have hi := snd twoCellsCode nodeCode
  have hb := bool_and' (properly_poly.comp (hh.fst'.prod hi))
    (properly_poly.comp ((hh.fst'.fst'.prod hi).prod hh.snd'))
  have hp := fst upperCode nodeCode
  have hv := snd upperCode nodeCode
  have hz := (hp.fst'.fst'.prod hv).prod hp.snd'
  have between := filterWith hb hz hp.fst'.snd'
  exact bool_and' (properly_poly.comp hz) ((listIsEmpty' nodeCode).comp between)

attribute [local irreducible] immediate

theorem atlas_poly : ComputableInPolyTime
    (fun p : ℕ × Cells => atlas p.1 p.2) familyCode atlasCode := by
  have hp := fst familyCode nodeCode
  have hu := snd familyCode nodeCode
  have hl := filterWith immediate_poly id' hp.snd'
  exact mapWith (hu.prod hl) id' (snd encUnary nodesCode)
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.atlas_poly
