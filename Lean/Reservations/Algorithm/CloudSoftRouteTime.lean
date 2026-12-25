import CloudSoftRoute
import CloudSoftAccessTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Runtime of the graph queries -/
namespace Reservations.Paper.Ribbon
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Flex.Measure
set_option maxHeartbeats 1800000
set_option maxRecDepth 8100

abbrev trailCode := encPair boardCode nodesCode

attribute [local irreducible] encNat encRat encUnary encList encPair equalCity listedIn access avoids
variable {α : Type} {src : α ↪ List Bool} {t : α → Trail}
    {a b i : α → Cell} {K : α → Cells} {v : α → Rate}

theorem path_time (ht : ComputableInPolyTime t src trailCode)
    (ha : ComputableInPolyTime a src nodeCode) (hb : ComputableInPolyTime b src nodeCode)
    (hi : ComputableInPolyTime i src nodeCode) :
    ComputableInPolyTime (fun z => path (t z) (a z) (b z) (i z)) src encBool := by
  have n := ht.fst'.fst'
  have rest := avoids_poly.comp ((n.prod hi).prod ht.snd')
  have seek := access_poly.comp ((ht.fst'.prod rest).prod ha)
  exact listedIn_poly.comp ((n.prod seek).prod hb)

theorem pairs_time (hk : ComputableInPolyTime K src nodesCode) :
    ComputableInPolyTime (fun z => (K z).flatMap fun u => (K z).map fun w => (u,w)) src
      (encList sidesCode) := by
  have p := fst nodesCode nodeCode
  have q := snd nodesCode nodeCode
  exact flatMapWith (mapWith (id' (encIn:=sidesCode)) q p) hk hk

theorem regionEdges_time (hv : ComputableInPolyTime v src rateCode)
    (hk : ComputableInPolyTime K src nodesCode) :
    ComputableInPolyTime (fun z => regionEdges (v z) (K z)) src (encList sidesCode) :=
  filterWith Measure.adjacent_poly hv (pairs_time hk)

attribute [local irreducible] regionEdges
theorem component_time (hv : ComputableInPolyTime v src rateCode)
    (hk : ComputableInPolyTime K src nodesCode) (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun z => component (v z) (K z) (a z)) src nodesCode := by
  have n := hv.fst'.fst'
  have g := regionEdges_time hv hk
  have seek := access_poly.comp (((n.prod g).prod hk).prod ha)
  exact filterWith listedIn_poly (n.prod seek) hk

end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.component_time
#print axioms Reservations.Paper.Ribbon.path_time
