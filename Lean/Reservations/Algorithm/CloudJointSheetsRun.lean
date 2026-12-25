import CloudJointTreeTime
import CloudJointSheetsMarker
import CloudJointSheetsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary time bounds from a list of scheduled sheets -/
namespace Reservations.Paper.Cable.OldRows
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 10400

abbrev allCode := encList sheetCode
abbrev firstCode := encPair fullCode linksCode
abbrev chosenCode := encPair nodeCode allCode
abbrev layoutCode := encPair firstCode chosenCode
abbrev dataCode := encPair layoutCode linksCode
abbrev taskCode := encPair sheetCode encNat
abbrev dispatchCode := encPair kitDataCode linksCode

section
attribute [local irreducible] encBits encNat encUnary encRat encList encPair book survey port strip

theorem initial_poly : ComputableInPolyTime initial layoutCode kitDataCode := by
  have f := fst firstCode chosenCode
  have k := snd firstCode chosenCode
  have a := (ComputableInPolyTime.map (fst sampleCode nodesCode)).comp k.snd'
  have r := book_poly.comp (f.fst'.prod (k.fst'.prod a))
  exact f.fst'.prod (f.snd'.prod r)

theorem active_poly : ComputableInPolyTime active layoutCode allCode := by
  have inList := contains (fst nodeCode sheetCode) (snd nodeCode sheetCode).fst'.fst'.fst'.fst'
  have k := snd firstCode chosenCode
  exact (listReverse sheetCode).comp (filterWith inList k.fst' k.snd')

theorem indexed_poly {α β : Type} {i : α ↪ List Bool} {o : β ↪ List Bool}
    {f : α → Sheet → ℕ → β}
    (p : ComputableInPolyTime (fun x : α × Sheet × ℕ => f x.1 x.2.1 x.2.2)
      (encPair i taskCode) o) :
    ComputableInPolyTime (fun x : α × List Sheet => indexed (f x.1) x.2)
      (encPair i allCode) (encList o) := by
  have a := fst (encPair i allCode) encNat
  have n := snd (encPair i allCode) encNat
  have row := listGetD_binary (encA:=sheetCode) default a.snd' n
  have act := p.comp (a.fst'.prod (row.prod n))
  have count := (length_list sheetCode).comp (snd i allCode)
  exact mapWith act id' (binary_range.comp count)

theorem panel_poly (h : ℚ) :
    ComputableInPolyTime (fun x : KitData × Sheet × ℕ => panel h x.1 x.2.1 x.2.2)
      (encPair kitDataCode taskCode) Pins.occupiedCode := by
  have a := fst kitDataCode taskCode
  have p := snd kitDataCode taskCode
  have q := port_poly.comp ((a.fst'.prod p.fst').prod p.snd')
  exact q.prod ((strip_poly h).comp (a.prod p.fst'.fst'))

attribute [local irreducible] initial active items tickets marker root past
theorem placeRows_poly (h : ℚ) :
    ComputableInPolyTime (placeRows h) layoutCode Pins.bundleCode := by
  have p := initial_poly
  have r := p.snd'.snd'
  have extras := (items_poly.comp (p.fst'.prod r)).prod (tickets_poly.comp r)
  have source := p.fst'.prod ((root_poly.comp p).prod extras)
  have ps := (indexed_poly (f:=panel h) (panel_poly h)).comp (p.prod active_poly)
  exact source.prod ((MarkerBuild.mirror_poly.comp p.snd'.fst').prod ps)

theorem event_poly :
    ComputableInPolyTime (fun x : (KitData × Rows) × Sheet × ℕ =>
      event x.1.1 x.1.2 x.2.1 x.2.2) (encPair dispatchCode taskCode) MarkerBuild.eventCode := by
  have a := fst dispatchCode taskCode
  have p := snd dispatchCode taskCode
  have q := port_poly.comp ((a.fst'.fst'.prod p.fst').prod p.snd')
  have e := listGetD_binary (encA:=indexCode) default a.snd' p.fst'.fst'.fst'.fst'.fst'
  have line : ComputableInPolyTime (fun x : (KitData × Rows) × Sheet × ℕ => (x.2.1.1,[]))
      (encPair dispatchCode taskCode) lineCode := p.fst'.fst'.prod (const [])
  have n := clock_poly.comp (a.fst'.snd'.snd'.snd'.prod line)
  exact q.prod (e.prod n)

attribute [local irreducible] event
theorem buildMarker_poly :
    ComputableInPolyTime buildMarker dataCode MarkerBuild.setupCode := by
  have x := fst layoutCode linksCode
  have p := initial_poly.comp x
  have args := p.prod (snd layoutCode linksCode)
  have rows := (indexed_poly (f:=fun y : KitData × Rows => event y.1 y.2) event_poly).comp
    (args.prod (active_poly.comp x))
  have r := p.snd'.snd'
  have lists := (past_poly.comp r).prod rows
  have base := MarkerBuild.base_poly.comp (p.snd'.fst'.prod lists)
  exact (p.fst'.prod (base.prod lists)).prod (marker_poly.comp r)
end

end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.placeRows_poly
#print axioms Reservations.Paper.Cable.OldRows.buildMarker_poly
