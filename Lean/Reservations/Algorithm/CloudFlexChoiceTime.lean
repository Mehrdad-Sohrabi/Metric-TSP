import CloudFlexChoice
import CloudFlexTime
import CloudFlexStepsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Cost of assigning a successor to every original cell
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 580000

abbrev modeCode := encPair encBool nodesCode
abbrev menuCode := encPair nodeCode nodesCode
abbrev atlasCode := encList menuCode
abbrev scoresCode := encPair (encPair encUnary modeCode) (encList rowCode)
abbrev scoreInputCode := encPair scoresCode nodeCode
abbrev winnerCode := encPair scoresCode nodesCode
abbrev ScoreInput := ((ℕ × Priority) × Shares) × Cell

section
attribute [local irreducible] encUnary encNat encRat encPair encList mass contained

theorem omitted_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell) × Cells => omitted p.1.1 p.2 p.1.2)
      (encPair inclusionCode nodesCode) encBool := by
  have h := filterWith equalCity_poly (fst inclusionCode nodesCode) (snd inclusionCode nodesCode)
  exact bool_not.comp ((listIsEmpty' nodeCode).comp h)

theorem rankShare_poly :
    ComputableInPolyTime (fun p : (Bool × Bool) × ℚ => rankShare p.1.1 p.1.2 p.2)
      (encPair (encPair encBool encBool) encRat) encRat := by
  have hp := fst (encPair encBool encBool) encRat
  have hu := snd (encPair encBool encBool) encRat
  have hpos := ComputableInPolyTime.ite hp.snd' (const 1) (rat_add' (const 1) hu)
  exact ComputableInPolyTime.ite hp.fst' (ite_decide (rat_lt' (const 0) hu) hpos (const 0)) hu

attribute [local irreducible] rankShare omitted

theorem score_poly :
    ComputableInPolyTime (fun p : ScoreInput => score p.1.1.1 p.1.1.2 p.1.2 p.2)
      scoreInputCode encRat := by
  have hp := fst scoresCode nodeCode
  have hu := snd scoresCode nodeCode
  have hq := hp.fst'.fst'.prod hu
  have hm := hp.fst'.snd'
  have ho := omitted_poly.comp (hq.prod hm.snd')
  exact rankShare_poly.comp ((hm.fst'.prod ho).prod (mass_poly.comp (hq.prod hp.snd')))

attribute [local irreducible] score

theorem winners_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Priority) × Shares) × Cells => winners p.1.1.1 p.1.1.2 p.1.2 p.2)
      winnerCode nodesCode := by
  have hp := fst scoreInputCode nodeCode
  have hq := snd scoreInputCode nodeCode
  have hlt := rat_lt' (score_poly.comp hp) (score_poly.comp (hp.fst'.prod hq))
  have hL := fst winnerCode nodeCode
  have hU := snd winnerCode nodeCode
  have hfs := filterWith hlt (hL.fst'.prod hU) hL.snd'
  exact filterWith ((listIsEmpty' nodeCode).comp hfs) id' (snd scoresCode nodesCode)

attribute [local irreducible] winners

theorem chooseChild_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Priority) × Shares) × Menu => chooseChild p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair scoresCode menuCode) nodeCode := by
  have hp := fst scoresCode menuCode
  have hv := snd scoresCode menuCode
  exact listHeadDWithInput (winners_poly.comp (hp.prod hv.snd')) hv.fst'

theorem transitions_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Priority) × Shares) × Atlas => transitions p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair scoresCode atlasCode) stepsCode :=
  mapWith ((snd scoresCode menuCode).fst'.prod chooseChild_poly)
    (fst scoresCode atlasCode) (snd scoresCode atlasCode)
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.transitions_poly
