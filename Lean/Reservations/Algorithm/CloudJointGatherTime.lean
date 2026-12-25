import CloudJointGather
import CloudJointProbeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial cost of the path assembly -/
namespace Reservations.Paper.Cable.PathBoard
open Board Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 145000
set_option maxRecDepth 9000

abbrev pathData := encPair dataCode indexCode
abbrev pathJobCode := encPair encUnary (encPair linksCode (encPair linksCode nodeCode))
abbrev splitJobCode := encPair pathJobCode indexCode
abbrev threeCode := encPair nodeCode (encPair nodeCode nodeCode)

section
attribute [local irreducible] search encPair encList encNat encUnary encRat

theorem blocked_poly :
    ComputableInPolyTime (fun q : ((ℕ × Rows) × Index) × ℕ =>
      blocked q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair pathData encNat) nodeCode := by
  have p := fst pathData encNat
  have y := snd pathData encNat
  have u := fst indexCode indexCode
  have v := snd indexCode indexCode
  have pred := bool_not.comp (bool_or' (decide_eq' v u)
    (decide_eq' v (u.snd'.prod u.fst')))
  have rows := filterWith pred p.snd' p.fst'.snd'
  exact (search_poly.comp ((p.fst'.fst'.prod rows).prod y))

attribute [local irreducible] blocked

theorem reachesOther_poly :
    ComputableInPolyTime (fun q : (PathJob × Index) × ℕ => reachesOther q.1.1 q.1.2 q.2)
      (encPair splitJobCode encNat) encBool := by
  have p := fst splitJobCode encNat
  have t := p.fst'
  have y := snd splitJobCode encNat
  have tr := (t.fst'.prod t.snd'.fst').prod p.snd'
  have seen := search_poly.comp ((t.fst'.prod t.snd'.snd'.fst').prod y)
  have avoided := blocked_poly.comp (tr.prod y)
  have r := fst threeCode encNat
  have v := snd threeCode encNat
  have hit := bool_and' (bool_and' (contains r.fst' v) (contains r.snd'.fst' v))
    (bool_not.comp (contains r.snd'.snd' v))
  have key := t.snd'.snd'.snd'.prod (seen.prod avoided)
  have found := filterWith hit key (binary_range.comp t.fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp found)

attribute [local irreducible] reachesOther

theorem separates_poly :
    ComputableInPolyTime (fun q : PathJob × Index => separates q.1 q.2)
      splitJobCode encBool := by
  have r := fst splitJobCode encNat
  have y := snd splitJobCode encNat
  have hit := bool_and' (contains r.fst'.snd'.snd'.snd' y) reachesOther_poly
  have found := filterWith hit id' (binary_range.comp (fst pathJobCode indexCode).fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp found)

theorem paths_poly : ComputableInPolyTime paths pathJobCode linksCode :=
  filterWith separates_poly id' (snd encUnary (encPair linksCode
    (encPair linksCode nodeCode))).snd'.fst'

end
end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.paths_poly
