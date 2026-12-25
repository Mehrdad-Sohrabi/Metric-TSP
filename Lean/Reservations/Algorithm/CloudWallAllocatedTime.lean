import CloudWallAllocated
import CloudWallEarlyTime
import CloudKeepMarginsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial scans for the prior mass and every incident transfer -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Flex Flex.Measure Cable
set_option maxHeartbeats 2700000
set_option maxRecDepth 10100

abbrev pairEvalCode := encPair evaluationCode evaluationCode
abbrev traceCode := encList evaluationCode
abbrev dueAtCode := encPair traceCode evaluationCode
abbrev amountAtCode := encPair dueAtCode nodeCode
abbrev twoCode := encPair dueAtCode evaluationCode

section
attribute [local irreducible] encPair encList encUnary encNat encRat link weight above up Flex.Measure.pair listedIn

theorem localStep_poly :
    ComputableInPolyTime (fun p : Evaluation × Evaluation => localStep p.1 p.2)
      pairEvalCode encBool := by
  have h := fst evaluationCode evaluationCode
  have s := snd evaluationCode evaluationCode
  exact listedIn_poly.comp ((h.fst'.fst'.fst'.prod h.snd'.snd'.fst').prod s.snd'.fst'.fst'.fst')

theorem sameRegion_poly :
    ComputableInPolyTime (fun p : List Evaluation × Evaluation => sameRegion p.1 p.2)
      dueAtCode traceCode :=
  filterWith localStep_poly (snd traceCode evaluationCode) (fst traceCode evaluationCode)

theorem before_poly :
    ComputableInPolyTime (fun p : Evaluation × Evaluation => before p.1 p.2)
      pairEvalCode encBool := by
  have a := fst evaluationCode evaluationCode
  have b := snd evaluationCode evaluationCode
  have absent := bool_not.comp listedIn_poly
  have xs := liveAt_poly.comp a.snd'.fst'
  exact bool_not.comp (seesWith absent (a.fst'.fst'.fst'.prod b.snd'.fst'.snd'.fst') xs)

attribute [local irreducible] before localStep sameRegion

theorem previous_poly :
    ComputableInPolyTime (fun p : (List Evaluation × Evaluation) × Cell =>
      previous p.1.1 p.1.2 p.2) amountAtCode encRat := by
  have a := fst atCode evaluationCode
  have b := snd atCode evaluationCode
  have test := before_poly.comp (a.fst'.prod b)
  have cost := ComputableInPolyTime.ite test (weight_poly.comp (b.prod a.snd')) (const 0)
  have q := fst dueAtCode nodeCode
  have row := q.snd'.prod (snd dueAtCode nodeCode)
  exact rationalSum_poly.comp (mapWith cost row (sameRegion_poly.comp q))

theorem outsideRegion_poly : ComputableInPolyTime outsideRegion evaluationCode nodeCode := by
  have g := id' (encIn:=evaluationCode)
  have vs := binary_range.comp g.fst'.fst'.fst'
  have k := (flatten encNat).comp g.snd'.snd'.fst'
  exact filterWith (bool_not.comp (contains (fst nodeCode encNat) (snd nodeCode encNat))) k vs

theorem overhead_poly :
    ComputableInPolyTime (fun g : Evaluation => above g.1 g.2.1.1) evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  exact above_poly.comp (g.fst'.prod g.snd'.fst'.fst')

theorem top_poly : ComputableInPolyTime top evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have m := g.fst'.prod g.snd'.snd'.fst'
  have a := g.snd'.fst'.fst'
  have u := up_poly.comp (m.prod a.fst')
  have v := up_poly.comp (m.prod a.snd')
  exact rat_sub' (rat_add' u v) overhead_poly

theorem room_poly : ComputableInPolyTime (fun p : Evaluation × Cell => room p.1 p.2)
    atCode encRat := by
  have g := fst evaluationCode nodeCode
  have a := snd evaluationCode nodeCode
  have u := pair_poly.comp (g.fst'.fst'.prod (a.prod (outsideRegion_poly.comp g)))
  have v := up_poly.comp ((g.fst'.prod g.snd'.snd'.fst').prod a)
  exact rat_sub' (rat_add' u v) (overhead_poly.comp g)

attribute [local irreducible] primary chargeB encBool

theorem required_poly : ComputableInPolyTime required evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  exact ComputableInPolyTime.ite (primary_poly.comp (g.fst'.prod g.snd'.fst')) chargeB_poly (const 0)

attribute [local irreducible] required room previous

theorem fraction_poly :
    ComputableInPolyTime (fun p : (List Evaluation × Evaluation) × Cell =>
      fraction p.1.1 p.1.2 p.2) amountAtCode encRat := by
  have g := (fst dueAtCode nodeCode).snd'
  have a := snd dueAtCode nodeCode
  have t := rat_sub' (required_poly.comp g) (room_poly.comp (g.prod a))
  exact rat_div' (maxPoly (const 0) t) previous_poly

attribute [local irreducible] fraction

theorem transfer_poly :
    ComputableInPolyTime (fun p : ((List Evaluation × Evaluation) × Evaluation) × Cell =>
      transfer p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair twoCode nodeCode) encRat := by
  have t := fst twoCode nodeCode
  have a := snd twoCode nodeCode
  have part := fraction_poly.comp ((t.fst'.fst'.prod t.snd').prod a)
  have mass := weight_poly.comp (t.fst'.snd'.prod a)
  exact ComputableInPolyTime.ite (before_poly.comp (t.snd'.prod t.fst'.snd'))
    (rat_mul' part mass) (const 0)

attribute [local irreducible] transfer

theorem allocated_poly :
    ComputableInPolyTime (fun p : List Evaluation × Evaluation => allocated p.1 p.2)
      dueAtCode encRat := by
  have a := (snd dueAtCode evaluationCode).snd'.fst'.fst'
  have x := id' (encIn:=twoCode)
  have one := rat_add' (transfer_poly.comp (x.prod a.fst')) (transfer_poly.comp (x.prod a.snd'))
  exact rationalSum_poly.comp (mapWith one id' sameRegion_poly)

theorem shortage_poly : ComputableInPolyTime shortage evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have p := g.snd'.fst'.fst'
  have u := excess_poly.comp (g.prod p.fst')
  have v := excess_poly.comp (g.prod p.snd')
  have m := rat_mul' (const 2) (rat_add' (const 1) trialRate_poly)
  have s := distinctCells_poly.comp (g.fst'.fst'.fst'.prod g.snd'.snd'.snd')
  exact rat_sub' (rat_add' (rat_add' m u) v) (rationalSum_poly.comp (mapWith weight_poly g s))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.allocated_poly
#print axioms Reservations.Paper.Due.shortage_poly
