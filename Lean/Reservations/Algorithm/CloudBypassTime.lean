import CloudBypassOptions
import CloudBlockForkTime
import CloudKeepAimTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every list product in the edit search has fixed arity. The comparison
key is a unary count of distinct vertices, bounded by the block size. -/
namespace Reservations.Paper.Basis.Bypass
open Flex Flex.Measure ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
open MetricTSP SmallCut
set_option maxHeartbeats 2700000
set_option maxRecDepth 12600

abbrev panelCode := Sections.panelEnc
abbrev edgeCode := encPair panelCode sidesCode
abbrev caseCode := encPair panelCode nodeCode
abbrev arcPair := encPair sidesCode sidesCode
abbrev axial := encPair arcPair positionCode
abbrev choiceCode := encPair arcPair indexCode
abbrev searchCode := encPair (encPair (encPair historyCode nodesCode) (encList rowEnc)) nodeCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair
attribute [local irreducible] equalCity listedIn Measure.adjacent Ribbon.access avoids
  passes Sections.highDegree distinctCells edgePairs

theorem branch_time :
    ComputableInPolyTime (fun p : (Panel × Cell) × Arc =>
      Pendant.branch p.1.1.1.1.1.1.1 p.1.1.2.2 p.1.1.2.1 p.1.2 p.2.1 p.2.2)
      (encPair caseCode sidesCode) encBool := by
  have g := fst caseCode sidesCode
  have a := snd caseCode sidesCode
  have n := g.fst'.fst'.fst'.fst'.fst'.fst'
  have rem := avoids_poly.comp ((n.prod g.snd').prod g.fst'.snd'.fst')
  have side := Ribbon.access_poly.comp (((n.prod g.fst'.snd'.snd').prod rem).prod a.fst')
  exact listedIn_poly.comp ((n.prod side).prod a.snd')

attribute [local irreducible] Pendant.branch

theorem support_time :
    ComputableInPolyTime (fun p : (Panel × Arc) × Cell => support p.1.1 p.1.2 p.2)
      (encPair edgeCode nodeCode) encBool := by
  have g := fst edgeCode nodeCode
  have u := snd edgeCode nodeCode
  have n := g.fst'.fst'.fst'.fst'.fst'.fst'
  exact bool_or' (equalCity_poly.comp ((n.prod g.snd'.fst').prod u))
    (bool_not.comp (branch_time.comp ((g.fst'.prod u).prod g.snd')))

theorem span_time :
    ComputableInPolyTime (fun p : Panel × Arc => span p.1 p.2) edgeCode encUnary := by
  have z := fst panelCode sidesCode
  have area := filterWith support_time id' z.snd'.fst'
  exact (length_list nodeCode).comp (distinctCells_poly.comp
    (z.fst'.fst'.fst'.fst'.fst'.prod area))

theorem crossing_time :
    ComputableInPolyTime (fun p : (Panel × Cell) × Arc => crossing p.1.1 p.1.2 p.2)
      (encPair caseCode sidesCode) encBool := by
  have g := fst caseCode sidesCode
  have a := snd caseCode sidesCode
  have v := g.fst'.fst'.fst'.fst'
  have n := v.fst'.fst'
  have edge := Measure.adjacent_poly.comp (v.prod a)
  exact bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod a.fst').prod g.snd')))
    (bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod a.snd').prod g.snd')))
      (bool_and' edge (bool_not.comp branch_time)))

theorem pivot_time :
    ComputableInPolyTime (fun p : (Panel × Cell) × Arc => pivot p.1.1 p.1.2 p.2)
      (encPair caseCode sidesCode) encBool := by
  have g := fst caseCode sidesCode
  have a := snd caseCode sidesCode
  have grid := g.fst'.fst'.fst'
  have n := grid.fst'.fst'.fst'
  have l := g.snd'.prod a.fst'
  have r := g.snd'.prod a.snd'
  have neq := bool_not.comp (equalCity_poly.comp ((n.prod a.fst').prod a.snd'))
  have low := bool_not.comp (seesWith Sections.highDegree_poly
    ((g.fst'.prod l).prod a.snd') g.fst'.snd'.fst')
  exact bool_and' (passes_poly.comp (grid.prod l))
    (bool_and' (passes_poly.comp (grid.prod r))
      (bool_and' neq (bool_and' low (bool_not.comp branch_time))))

attribute [local irreducible] crossing pivot span

theorem chords_time :
    ComputableInPolyTime (fun p : Panel × Cell => chords p.1 p.2)
      caseCode (encList sidesCode) := by
  have k := (fst panelCode nodeCode).snd'.fst'
  exact filterWith crossing_time id' (Pendant.product_time k k)

theorem pairs_time :
    ComputableInPolyTime (fun p : Panel × Cell => pairs p.1 p.2)
      caseCode (encList sidesCode) := by
  have k := (fst panelCode nodeCode).snd'.fst'
  exact filterWith pivot_time id' (Pendant.product_time k k)

attribute [local irreducible] chords pairs
theorem shortest_time :
    ComputableInPolyTime (fun p : Panel × Cell => shortest p.1 p.2)
      caseCode (encList sidesCode) := by
  have r := fst edgeCode sidesCode
  have a := snd edgeCode sidesCode
  have test := unary_lt' (span_time.comp (r.fst'.prod a)) (span_time.comp r)
  have g := fst caseCode sidesCode
  have s := snd caseCode sidesCode
  have earlier := seesWith test (g.fst'.prod s) (chords_time.comp g)
  exact filterWith (bool_not.comp earlier) id' chords_time

attribute [local irreducible] shortest Measure.below

theorem entries_unary :
    ComputableInPolyTime (fun p : Panel × Cell => entries p.1 p.2)
      caseCode (encList axial) := by
  have v := (fst panelCode nodeCode).fst'.fst'.fst'
  have r := fst rateCode axial
  have x := snd rateCode axial
  have check := below_poly.comp ((r.prod x.fst'.snd').prod x.snd')
  exact filterWith check v (Pendant.product_time
    (Pendant.product_time pairs_time shortest_time) (SmallCut.pairs_poly.comp v.fst'.fst'))

theorem entries_time :
    ComputableInPolyTime (fun p : Panel × Cell => entries p.1 p.2)
      caseCode (encList choiceCode) := by
  have a := fst arcPair positionCode
  have i := snd arcPair positionCode
  have lift := a.prod ((unary_to_binary.comp i.fst').prod (unary_to_binary.comp i.snd'))
  have trans : ComputableInPolyTime (fun x : Choice => x) axial choiceCode := lift
  simpa only [Function.comp_def,show (fun x : Choice => x) = id from rfl,List.map_id] using
    (ComputableInPolyTime.map trans).comp entries_unary

attribute [local irreducible] entries Sections.links
theorem options_time :
    ComputableInPolyTime (fun p : ((History × Cells) × List Row) × Cell =>
      options p.1.1.1 p.1.1.2 p.1.2 p.2) searchCode (encList choiceCode) := by
  have g := fst (encPair (encPair historyCode nodesCode) (encList rowEnc)) nodeCode
  exact entries_time.comp ((g.fst'.fst'.prod (g.fst'.snd'.prod
    (Sections.links_poly.comp g.snd'))).prod (snd _ _))

end
end Reservations.Paper.Basis.Bypass
#print axioms Reservations.Paper.Basis.Bypass.options_time
