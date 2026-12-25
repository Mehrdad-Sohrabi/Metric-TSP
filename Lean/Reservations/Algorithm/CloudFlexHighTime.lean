import CloudFlexHigh
import CloudFlexAssignTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial running time of the complete prescribed-direction predicate -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime Column Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 9400

abbrev targetCode := encPair evaluationCode nodeCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair adjacent listedIn
attribute [local irreducible] clock increment trialRate link excess canAssign

theorem leftSmall_poly : ComputableInPolyTime leftSmall evaluationCode encBool := by
  have g := id' (encIn:=evaluationCode)
  have a := g.snd'.fst'.fst'
  exact rat_le' (excess_poly.comp (g.prod a.fst')) (excess_poly.comp (g.prod a.snd'))

theorem lesser_poly : ComputableInPolyTime lesser evaluationCode nodeCode := by
  have a := (id' (encIn:=evaluationCode)).snd'.fst'.fst'
  exact ComputableInPolyTime.ite leftSmall_poly a.fst' a.snd'

theorem greater_poly : ComputableInPolyTime greater evaluationCode nodeCode := by
  have a := (id' (encIn:=evaluationCode)).snd'.fst'.fst'
  exact ComputableInPolyTime.ite leftSmall_poly a.snd' a.fst'

theorem tall_poly : ComputableInPolyTime tall evaluationCode encBool := by
  have g := id' (encIn:=evaluationCode)
  have a := g.snd'.fst'.fst'
  have m := maxPoly (excess_poly.comp (g.prod a.fst')) (excess_poly.comp (g.prod a.snd'))
  exact bool_and' (rat_le' (const fH) trialRate_poly) (rat_lt' (const y) m)

theorem fullRise_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => fullRise p.1 p.2)
      targetCode encRat := by
  have g := fst evaluationCode nodeCode
  exact increment_poly.comp (((g.fst'.prod g.snd'.fst').prod g.snd'.snd'.snd').prod
    (snd evaluationCode nodeCode))

attribute [local irreducible] fullRise lesser greater tall

theorem largePart_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => largePart p.1 p.2)
      targetCode encRat := by
  have g := fst evaluationCode nodeCode
  have u := snd evaluationCode nodeCode
  have z := trialRate_poly.comp g
  have t := clock_poly.comp (((g.fst'.prod g.snd'.fst').prod g.snd'.snd'.snd').prod u)
  have m := link_poly.comp (g.fst'.prod ((greater_poly.comp g).prod u))
  have cover := rat_le' (rat_sub' (const 1) z) (rat_add' t m)
  exact ite_decide (rat_lt' z (const (1-theta))) (ite_decide cover fullRise_poly (const 0))
    (minPoly fullRise_poly m)

theorem highTarget_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Cell => highTarget p.1.1 p.1.2 p.2)
      (encPair sourceTestCode nodeCode) encBool := by
  have p := fst sourceTestCode nodeCode
  have u := snd sourceTestCode nodeCode
  have eligible := listedIn_poly.comp ((p.fst'.fst'.fst'.fst'.prod p.snd').prod u)
  exact bool_and' eligible (rat_lt' (const 0) (fullRise_poly.comp (p.fst'.prod u)))

attribute [local irreducible] highTarget largePart

theorem allowed_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Arc => allowed p.1.1 p.1.2 p.2)
      assignmentCode encBool := by
  have p := fst sourceTestCode sidesCode
  have a := snd sourceTestCode sidesCode
  have g := p.fst'
  have u := g.fst'.fst'.fst'.prod a.fst'
  have le := equalCity_poly.comp (u.prod (lesser_poly.comp g))
  have ge := equalCity_poly.comp (u.prod (greater_poly.comp g))
  have h := highTarget_poly.comp (p.prod a.snd')
  have r := largePart_poly.comp (g.prod a.snd')
  have t := fullRise_poly.comp (g.prod a.snd')
  have small := bool_and' le (bool_and' h (rat_lt' (const 0) (rat_sub' t r)))
  have large := bool_and' h (rat_lt' (const 0) r)
  exact ComputableInPolyTime.ite (tall_poly.comp g)
    (ComputableInPolyTime.ite ge large small) canAssign_poly

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.allowed_poly
