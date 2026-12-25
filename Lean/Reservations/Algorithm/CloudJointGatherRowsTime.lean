import CloudJointGatherRows
import CloudJointGatherTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Composing the path preparation with the full comparison -/
namespace Reservations.Paper.Cable.PathBoard
open Board Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 920000
set_option maxRecDepth 8800

abbrev stationCode := encPair wireCode (encPair stripCode threeCode)
abbrev stationsCode := encList stationCode
abbrev headerCode := encPair linksCode stationsCode
abbrev rosterRestCode := encPair linksCode (encPair (encList itemCode) stationsCode)
abbrev rosterCode := encPair linksCode rosterRestCode

section
attribute [local irreducible] paths encPair encList encNat encUnary encRat

theorem pathway_poly :
    ComputableInPolyTime (fun q : Rows × Strip × City => pathway q.1 q.2.1 q.2.2)
      (encPair linksCode (encPair stripCode nodeCode)) linksCode := by
  have tree := fst linksCode (encPair stripCode nodeCode)
  have r := snd linksCode (encPair stripCode nodeCode)
  have g := r.fst'.snd'.fst'
  have n := (length_list nodeCode).comp g.fst'
  exact paths_poly.comp (n.prod (tree.prod (g.snd'.prod r.snd')))

theorem corridor_poly :
    ComputableInPolyTime (fun q : Rows × Station => corridor q.1 q.2)
      (encPair linksCode stationCode) linksCode := by
  have tree := fst linksCode stationCode
  have r := (snd linksCode stationCode).snd'
  exact pathway_poly.comp (tree.prod (r.fst'.prod r.snd'.snd'.fst'))

theorem leads_poly :
    ComputableInPolyTime (fun q : (Rows × Stations) × Station => leads q.1.1 q.1.2 q.2)
      (encPair headerCode stationCode) linksCode := by
  have b := fst headerCode stationCode
  have r := snd headerCode stationCode
  have pred := priorWire_poly.comp ((fst wireCode stationCode).prod
    (snd wireCode stationCode).fst')
  have rows := filterWith pred r.fst' b.snd'
  have edges := (flatten indexCode).comp (mapWith corridor_poly b.fst' rows)
  exact (listAppend indexCode).comp (r.snd'.fst'.snd'.snd'.prod edges)

attribute [local irreducible] pathway corridor leads

theorem survey_poly :
    ComputableInPolyTime (fun q : (Rows × Stations) × Station => survey q.1.1 q.1.2 q.2)
      (encPair headerCode stationCode) probeCode := by
  have b := fst headerCode stationCode
  have r := snd headerCode stationCode
  have t := r.snd'.fst'
  have sets := r.snd'.snd'
  have n := (length_list nodeCode).comp t.snd'.fst'.fst'
  have path := pathway_poly.comp (b.fst'.prod (t.prod sets.fst'))
  exact r.fst'.prod (n.prod (leads_poly.prod (path.prod sets.snd'.snd')))

theorem preparePlan_poly : ComputableInPolyTime preparePlan rosterCode planCode := by
  have b := fst linksCode rosterRestCode
  have d := snd linksCode rosterRestCode
  have ps := d.snd'.snd'
  have strips := (ComputableInPolyTime.map (snd wireCode (encPair stripCode threeCode)).fst').comp ps
  have probes := mapWith survey_poly (b.prod ps) ps
  exact d.fst'.prod (strips.prod (d.snd'.fst'.prod probes))

theorem runRoster_poly : ComputableInPolyTime runRoster rosterCode answerCode :=
  PathBoard.run_poly.comp preparePlan_poly

end
end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.runRoster_poly
