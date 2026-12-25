import CloudFlexMarkReady
import CloudFlexMarkTime
import CloudJointSheetsRun
import CloudJointGatherTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial-time generation of the complete marker comparison -/
namespace Reservations.Paper.Cable.Fresh
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2250000
set_option maxRecDepth 11000

abbrev terrainCode := encPair encUnary (encPair linksCode linksCode)
abbrev routeCode := encPair terrainCode indexCode
abbrev stripInputCode := encPair routeCode encNat
abbrev materialCode := encPair OldRows.kitDataCode OldRows.sheetCode

section
attribute [local irreducible] encPair encList encNat encRat encBool encUnary
attribute [local irreducible] PathBoard.blocked PathBoard.search

theorem point_poly : ComputableInPolyTime (fun p : ℕ × City => point p.1 p.2)
    (encPair encUnary nodeCode) encNat := by
  have test := contains (fst nodeCode encNat) (snd nodeCode encNat)
  have all := binary_range.comp (fst encUnary nodeCode)
  have yes := filterWith test (snd encUnary nodeCode) all
  exact listGetD_binary (encA:=encNat) 0 yes (const 0)

theorem crosses_poly : ComputableInPolyTime
    (fun p : ((ℕ × Rows × Rows) × Index) × Index =>
      crosses p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
    (encPair routeCode indexCode) encBool := by
  have x := fst routeCode indexCode
  have e := snd routeCode indexCode
  have g := x.fst'.fst'.prod x.fst'.snd'.fst'
  have z := PathBoard.blocked_poly.comp ((g.prod e).prod x.snd'.fst')
  exact bool_and' (bool_not.comp (contains x.fst'.snd'.snd' e))
    (bool_not.comp (contains z x.snd'.snd'))

attribute [local irreducible] crosses point

theorem build_poly : ComputableInPolyTime
    (fun p : ((ℕ × Rows × Rows) × Index) × ℕ =>
      build p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
    stripInputCode stripCode := by
  have h := fst routeCode encNat
  have paths := filterWith crosses_poly h h.fst'.snd'.fst'
  have low := h.fst'.fst'.prod h.fst'.snd'.snd'
  have side := PathBoard.search_poly.comp (low.prod h.snd'.snd')
  exact (snd routeCode encNat).prod (paths.prod side)

attribute [local irreducible] build OldRows.survey OldRows.strip Pins.cities

theorem materialize_poly : ComputableInPolyTime
    (fun p : OldRows.KitData × OldRows.Sheet => materialize p.1 p.2)
    materialCode stripCode := by
  have s := fst OldRows.kitDataCode OldRows.sheetCode
  have a := snd OldRows.kitDataCode OldRows.sheetCode
  have v := s.fst'.prod a
  have n := s.fst'.fst'
  have left := OldRows.survey_poly.comp (v.prod a.fst'.snd'.fst'.fst'.fst')
  have right := OldRows.survey_poly.comp (v.prod a.fst'.snd'.fst'.fst'.snd')
  have u := point_poly.comp (n.prod (Pins.cities_poly.comp left))
  have w := point_poly.comp (n.prod (Pins.cities_poly.comp right))
  have low := ((OldRows.strip_poly 0.025).comp (s.prod a.fst')).snd'.snd'
  have graph := MarkerBuild.mirror_poly.comp s.snd'.fst'
  have terrain := n.prod (graph.prod low)
  exact build_poly.comp ((terrain.prod (u.prod w)).prod a.fst'.fst'.fst'.fst')

attribute [local irreducible] materialize OldRows.initial OldRows.active

theorem cache_poly : ComputableInPolyTime cache OldRows.layoutCode cacheCode :=
  mapWith materialize_poly OldRows.initial_poly OldRows.active_poly

attribute [local irreducible] selected displaced cache

theorem portfolioData_poly :
    ComputableInPolyTime portfolioData OldRows.layoutCode OldRows.dataCode := by
  have a := fst OldRows.firstCode OldRows.chosenCode
  have p := (snd OldRows.firstCode OldRows.chosenCode).snd'
  have job := a.fst'.fst'.prod cache_poly
  have rows := a.prod ((selected_poly.comp job).prod p)
  have labels := displaced_poly.comp (job.prod ((length_list OldRows.sheetCode).comp p))
  exact rows.prod labels

theorem setup_poly : ComputableInPolyTime setup OldRows.layoutCode MarkerBuild.setupCode :=
  OldRows.buildMarker_poly.comp portfolioData_poly

end
end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.setup_poly

