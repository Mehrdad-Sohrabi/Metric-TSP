import CloudWallSite
import CloudWallCapTiming
import CloudWallAllocatedTime
import CloudWallFocusTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial site record evaluation on the actual ordered schedule -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Flex.Measure
set_option maxHeartbeats 2200000
set_option maxRecDepth 9400

abbrev recordInputCode := encPair (encPair traceCode viewCode) (encPair encBool amountCode)
section
attribute [local irreducible] encPair encList encRat encNat encUnary link weight
attribute [local irreducible] primary chargeB trialRate difference Flex.Measure.pair shortage top allocated

theorem primaryExcess_poly : ComputableInPolyTime primaryExcess evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  exact excess_poly.comp (g.prod g.snd'.fst'.fst'.fst')

theorem secondaryExcess_poly : ComputableInPolyTime secondaryExcess evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  exact excess_poly.comp (g.prod g.snd'.fst'.fst'.snd')

attribute [local irreducible] primaryExcess secondaryExcess

theorem saving_poly : ComputableInPolyTime saving evaluationCode encRat := by
  have a := rat_div' (rat_mul' (const Column.gamma) primaryExcess_poly) (const 2)
  have b := rat_div' (rat_mul' (const Column.gamma) secondaryExcess_poly) (const 2)
  exact rat_add' a (ite_decide (rat_le' difference_poly trialRate_poly) b (const 0))

theorem trials_poly : ComputableInPolyTime trials evaluationCode fourCode := by
  have g := id' (encIn:=evaluationCode)
  have z := maxPoly primaryExcess_poly secondaryExcess_poly
  have p := pair_poly.comp (g.fst'.fst'.prod g.snd'.fst'.fst')
  exact trialRate_poly.prod (chargeB_poly.prod (z.prod p))

theorem incidence_poly :
    ComputableInPolyTime (fun p : List Evaluation × Evaluation => incidence p.1 p.2)
      dueAtCode fourCode := by
  have s := snd traceCode evaluationCode
  have z := (difference_poly.comp s).prod (top_poly.comp s)
  exact (shortage_poly.comp s).prod (allocated_poly.prod z)

attribute [local irreducible] trials incidence saving

theorem record_poly : ComputableInPolyTime
    (fun p : (List Evaluation × View) × Bool × Amount =>
      record p.1.1 p.1.2 p.2.1 p.2.2) recordInputCode recordCode := by
  have p := id' (encIn:=recordInputCode)
  have v := p.fst'.snd'
  have g := v.fst'
  have main := primary_poly.comp (g.fst'.prod g.snd'.fst')
  have test := deficit_poly.comp (g.fst'.prod g.snd'.snd'.snd')
  have flags := main.prod (test.prod (p.snd'.fst'.prod (separated_poly.comp v)))
  have val := (trials_poly.comp g).prod (incidence_poly.comp (p.fst'.fst'.prod g))
  exact (flags.prod p.snd'.snd').prod (val.prod (saving_poly.comp g))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.record_poly
