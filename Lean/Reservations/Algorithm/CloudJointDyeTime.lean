import CloudJointDyeTrace
import CloudJointTintPass
import CloudJointColorsRun
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing all early names and both sets of selected indices -/
namespace Reservations.Paper.Cable.Coloring
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
abbrev observedCode := encPair PathBoard.stationCode linksCode
abbrev readingCode := encPair linksCode Pins.occupiedCode
abbrev pointCode := encPair Board.stripCode encNat

section
attribute [local irreducible] encPair encList encRat encBits encNat encUnary

theorem representative_poly :
    ComputableInPolyTime (fun q : Board.Strip × ℕ => representative q.1 q.2)
      pointCode indexCode := by
  have s := fst Board.stripCode encNat
  have n := (length_list nodeCode).comp s.snd'.fst'.fst'
  have search := PathBoard.search_poly.comp ((n.prod s.snd'.snd').prod (snd Board.stripCode encNat))
  exact s.fst'.prod (Fresh.point_poly.comp (n.prod search))

theorem seen_poly :
    ComputableInPolyTime (fun q : (PathBoard.Station × Rows) × ℕ => seen q.1.1 q.1.2 q.2)
      (encPair observedCode encNat) encBool := by
  have h := fst observedCode encNat
  have i := snd observedCode encNat
  have n := (length_list nodeCode).comp h.fst'.snd'.fst'.snd'.fst'.fst'
  have endpoint := PathBoard.endpoint_poly.comp ((n.prod h.snd').prod i)
  exact bool_or' (contains h.fst'.snd'.snd'.snd'.fst' i) endpoint

attribute [local irreducible] representative seen Pins.firstCity Pins.station PathBoard.corridor
theorem entry_poly :
    ComputableInPolyTime (fun q : Rows × Pins.Occupied => entry q.1 q.2)
      readingCode entryCode := by
  have p := snd linksCode Pins.occupiedCode
  have s := Pins.station_poly.comp p
  have trace := PathBoard.corridor_poly.comp ((fst linksCode Pins.occupiedCode).prod s)
  have n := (length_list nodeCode).comp p.snd'.snd'.fst'.fst'
  have visited := filterWith seen_poly (s.prod trace) (binary_range.comp n)
  have cells := p.fst'.snd'.snd'.snd'.snd'
  have left := Pins.firstCity_poly.comp cells.fst'
  have right := Pins.firstCity_poly.comp cells.snd'
  have a := representative_poly.comp (p.snd'.prod left)
  have b := representative_poly.comp (p.snd'.prod right)
  have history := mapWith representative_poly p.snd' visited
  exact p.fst'.fst'.snd'.fst'.prod (a.prod (b.prod history))

attribute [local irreducible] entry OldRows.placeRows
theorem entries_poly :
    ComputableInPolyTime entries OldRows.layoutCode entriesCode := by
  have p := (OldRows.placeRows_poly 0.025).snd'
  exact mapWith entry_poly p.fst' p.snd'

theorem sites_poly (b : Bool) :
    ComputableInPolyTime (sites b) entriesCode nodeCode :=
  (chosen_poly b).comp labels_poly

end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.sites_poly
#print axioms Reservations.Paper.Cable.Coloring.entries_poly
