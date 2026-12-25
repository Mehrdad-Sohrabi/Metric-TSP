import CloudFlexBProgram
import CloudFlexBVisibleTime
import CloudFlexWiringPairsTime
import CloudFlexWiringJobTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of both filtrations and the forest scan -/

namespace Reservations.Paper.Basis
open Flex Cable Flex.Measure Attach Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 700000
set_option maxRecDepth 9400

abbrev qiCode := encPair historyCode indexCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair Measure.adjacent distinctCells
attribute [local irreducible] heavy inside Measure.pair indices Attach.records Attach.run

theorem vertices_poly : ComputableInPolyTime vertices historyCode nodesCode := by
  have h := id' (encIn:=historyCode)
  exact distinctCells_poly.comp (h.fst'.fst'.fst'.fst'.prod h.fst'.snd')

attribute [local irreducible] vertices

theorem arc_poly :
    ComputableInPolyTime (fun p : History × Index => arc p.1 p.2) qiCode sidesCode :=
  Attach.records_poly.comp ((vertices_poly.comp (fst historyCode indexCode)).prod
    (snd historyCode indexCode))

attribute [local irreducible] arc

theorem graph_poly : ComputableInPolyTime graph historyCode linksCode := by
  have h := fst historyCode indexCode
  have test := Measure.adjacent_poly.comp (h.fst'.fst'.prod arc_poly)
  exact filterWith test id' (indices_poly.comp ((length_list nodeCode).comp vertices_poly))

attribute [local irreducible] graph

theorem pool_poly : ComputableInPolyTime pool historyCode linksCode :=
  filterWith (heavy_poly.comp ((fst historyCode indexCode).prod arc_poly)) id' graph_poly

theorem core_poly : ComputableInPolyTime core historyCode linksCode :=
  filterWith (inside_poly.comp ((fst historyCode indexCode).prod arc_poly)) id' graph_poly

theorem weight_poly :
    ComputableInPolyTime (fun p : History × Index => weight p.1 p.2) qiCode encRat := by
  have h := fst historyCode indexCode
  exact minPoly (const 1) (pair_poly.comp (h.fst'.fst'.fst'.prod arc_poly))

attribute [local irreducible] pool core weight

theorem band_poly {I G : History → Rows} (hi : ComputableInPolyTime I historyCode linksCode)
    (hg : ComputableInPolyTime G historyCode linksCode) :
    ComputableInPolyTime (fun H => band (weight H) (graph H) (I H) (G H)) historyCode stageCode := by
  have k := fst qiCode indexCode
  have cmp := rat_le' (weight_poly.comp k)
    (weight_poly.comp (k.fst'.prod (snd qiCode indexCode)))
  have h := fst historyCode indexCode
  have next := filterWith cmp id' (hg.comp h)
  have level := (listAppend indexCode).comp ((hi.comp h).prod next)
  exact (cons linksCode).comp (hi.prod (mapWith level id' graph_poly))

theorem instanceFor_poly : ComputableInPolyTime instanceFor historyCode packetCode := by
  have lo := band_poly core_poly pool_poly
  have hi := band_poly pool_poly graph_poly
  have stages := (listAppend linksCode).comp (lo.prod hi)
  exact (vertices_poly.prod graph_poly).prod ((const []).prod stages)

attribute [local irreducible] instanceFor

theorem solve_poly : ComputableInPolyTime solve historyCode (encList sidesCode) :=
  mapWith arc_poly id' (Attach.run_poly.comp instanceFor_poly)

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.solve_poly

