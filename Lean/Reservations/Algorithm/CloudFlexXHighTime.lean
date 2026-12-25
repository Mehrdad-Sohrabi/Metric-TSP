import CloudFlexXHigh
import CloudFlexXBranchTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary polynomial time for ordinary pool activation -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column
set_option maxHeartbeats 2200000
set_option maxRecDepth 8700

abbrev poolArg := encPair sourceTestCode nodeCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn equalCity
attribute [local irreducible] highTarget trialRate narrow opened tall greater lesser
attribute [local irreducible] allowed canAssign takesLarge

theorem owner_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Cell => owner p.1.1 p.1.2 p.2)
      poolArg nodeCode := by
  have b := fst sourceTestCode nodeCode
  have a := b.fst'.snd'.fst'.fst'
  have v := snd sourceTestCode nodeCode
  have ok := canAssign_poly.comp (b.prod (a.fst'.prod v))
  exact ComputableInPolyTime.ite ok a.fst' a.snd'

attribute [local irreducible] owner

theorem picks_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Cell => picks p.1.1 p.1.2 p.2)
      poolArg encBool := by
  have h := fst poolArg nodeCode
  have v := snd poolArg nodeCode
  have a := h.fst'.prod v
  have n := h.fst'.fst'.fst'.fst'.fst'
  have eq := equalCity_poly.comp ((n.prod (owner_poly.comp a)).prod h.snd')
  exact seesWith (bool_and' (highTarget_poly.comp a) eq) id'
    (fst sourceTestCode nodeCode).snd'

theorem availableFrom_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Cell => availableFrom p.1.1 p.1.2 p.2)
      poolArg encBool := by
  have h := fst poolArg nodeCode
  have v := snd poolArg nodeCode
  have ok := allowed_poly.comp (h.fst'.prod (h.snd'.prod v))
  exact seesWith ok id' (fst sourceTestCode nodeCode).snd'

attribute [local irreducible] picks availableFrom

theorem ordinarySign_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Cell => ordinarySign p.1.1 p.1.2 p.2)
      poolArg encBool := by
  have h := fst sourceTestCode nodeCode
  have g := h.fst'
  have source := g.fst'.fst'.fst'.prod (snd sourceTestCode nodeCode)
  have big := greater_poly.comp g
  have small := lesser_poly.comp g
  have u := equalCity_poly.comp (source.prod big)
  have v := equalCity_poly.comp (source.prod small)
  have lg := bool_and' (takesLarge_poly.comp h) (availableFrom_poly.comp (h.prod big))
  have sm := bool_and' v (availableFrom_poly.comp (h.prod small))
  have high := ComputableInPolyTime.ite u lg sm
  have z := trialRate_poly.comp g
  have mid := bool_and' (rat_lt' z (const fH)) sm
  exact ComputableInPolyTime.ite (tall_poly.comp g) high
    (ite_decide (rat_lt' z (const k0)) picks_poly mid)
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.ordinarySign_poly

