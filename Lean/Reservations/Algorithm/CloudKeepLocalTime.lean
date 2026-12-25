import CloudKeepLocal
import CloudKeepEvaluationTime
import CloudKeepMarginsTime
import CloudKeepPolicyTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The finite site test record is assembled in polynomial time -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

abbrev sideEvalCode := encPair evaluationCode encBool
abbrev poolCode := encPair evaluationCode nodesCode
abbrev bitsCode := encPair (encPair encBool encBool) encBool

section
attribute [local irreducible] encUnary encNat encRat encList encPair up above chargeB difference
attribute [local irreducible] excess offers listedIn primary deficit trialRate

theorem member_poly :
    ComputableInPolyTime (fun p : Evaluation × Bool => member p.1 p.2) sideEvalCode nodeCode := by
  have v := (fst evaluationCode encBool).snd'.fst'.fst'
  exact ComputableInPolyTime.ite (snd evaluationCode encBool) v.snd' v.fst'

theorem premium_poly : ComputableInPolyTime premium evaluationCode encRat := by
  have g := id' (encIn:=evaluationCode)
  have k := g.fst'.prod g.snd'.snd'.fst'
  have a := g.snd'.fst'.fst'
  have u := up_poly.comp (k.prod a.fst')
  have v := up_poly.comp (k.prod a.snd')
  exact rat_sub' (rat_add' u v) (above_poly.comp (g.fst'.prod a))

theorem missing_poly :
    ComputableInPolyTime (fun p : Evaluation × Bool => missing p.1 p.2) sideEvalCode encRat := by
  have g := fst evaluationCode encBool
  have w := chargeB_poly.comp g
  have h := premium_poly.comp g
  exact ComputableInPolyTime.ite (snd evaluationCode encBool)
    (rat_add' (rat_add' w (difference_poly.comp g)) h) (rat_add' w h)

theorem opened_poly : ComputableInPolyTime opened evaluationCode encBool := by
  have g := id' (encIn:=evaluationCode)
  exact bool_and' (primary_poly.comp (g.fst'.prod g.snd'.fst'))
    (deficit_poly.comp (g.fst'.prod g.snd'.snd'.snd'))

attribute [local irreducible] member premium missing opened

theorem localEnd_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Bool × Bool =>
      localEnd p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair poolCode (encPair encBool encBool)) Sign.endCode := by
  have a := fst poolCode (encPair encBool encBool)
  have b := snd poolCode (encPair encBool encBool)
  have g := a.fst'
  have pos := g.prod b.fst'
  have u := member_poly.comp pos
  have w := missing_poly.comp pos
  have e := excess_poly.comp (g.prod u)
  have offer := offers_poly.comp (((g.fst'.prod g.snd'.snd'.snd').prod u).prod w)
  have on := listedIn_poly.comp ((g.fst'.fst'.fst'.prod a.snd').prod u)
  exact u.prod ((e.prod w).prod (b.snd'.prod (offer.prod on)))

theorem siteData_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × (Bool × Bool) × Bool =>
      siteData p.1.1 p.1.2 p.2) (encPair poolCode bitsCode) Sign.siteCode := by
  have a := fst poolCode bitsCode
  have b := snd poolCode bitsCode
  have u := localEnd_poly.comp (a.prod ((const false).prod b.fst'.fst'))
  have v := localEnd_poly.comp (a.prod ((const true).prod b.fst'.snd'))
  have values := (trialRate_poly.comp a.fst').prod (difference_poly.comp a.fst')
  exact (u.prod v).prod (values.prod ((opened_poly.comp a.fst').prod b.snd'))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.siteData_poly
