import CloudJointAnchor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for identifying anchors and gathering all tests -/
namespace Reservations.Paper.Cable.Pins
open MetricTSP SmallCut Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1300000
set_option maxRecDepth 9600

abbrev detailsCode := encPair fullCode (encPair encRat nodeCode)
abbrev contactCode := encPair detailsCode nodesCode
abbrev offersCode := encList offerCode

section
attribute [local irreducible] encBits encPair encList encRat encUnary encNat edgeEntry edgePairs

theorem part_poly :
    ComputableInPolyTime (fun p : Survey × Index => part p.1.1 p.1.2 p.2)
      sourceCode encRat := by
  have p := fst localCode positionCode
  have e := snd localCode positionCode
  have x := SmallCut.edge_poly p.fst'.fst' p.fst'.snd'.snd' e.fst' e.snd'
  exact ite' passing_poly x (const 0)

theorem mass_poly :
    ComputableInPolyTime (fun p : Survey => mass p.1 p.2) localCode encRat := by
  have e := SmallCut.pairs_poly.comp (fst fullCode paidCode).fst'
  exact rationalSum_poly.comp (mapWith part_poly id' e)

theorem score_poly :
    ComputableInPolyTime (fun p : Details × City => score p.1 p.2)
      (encPair detailsCode nodeCode) offerCode := by
  have b := fst detailsCode nodeCode
  have a := snd detailsCode nodeCode
  have key := mask_poly.comp (b.fst'.fst'.prod a)
  have data := b.fst'.prod (b.snd'.fst'.prod (b.snd'.snd'.prod a))
  exact key.prod ((mass_poly.comp data).prod (prices_poly.comp data))

theorem beats_poly : ComputableInPolyTime beats (encPair offerCode offerCode) encBool := by
  have a := fst offerCode offerCode
  have b := snd offerCode offerCode
  have x := a.snd'.fst'
  have y := b.snd'.fst'
  exact bool_or' (rat_lt' x y) (bool_and' (decide_eq' x y)
    (higher_poly.comp (a.fst'.prod b.fst')))

attribute [local irreducible] score beats
theorem list_poly : ComputableInPolyTime Pins.menu contactCode offersCode :=
  mapWith score_poly (fst detailsCode nodesCode) (snd detailsCode nodesCode)

theorem heavy_poly : ComputableInPolyTime heavy contactCode offerCode :=
  (best_poly beats_poly ([],0,[])).comp list_poly

theorem marked_poly : ComputableInPolyTime marked contactCode linksCode := by
  have labels := (ComputableInPolyTime.map (snd encRat indexCode)).comp
    (snd encBits (encPair encRat quotesCode)).snd'
  exact (flatten indexCode).comp ((ComputableInPolyTime.map labels).comp list_poly)

attribute [local irreducible] heavy
theorem winnerEdge_poly : ComputableInPolyTime winnerEdge contactCode indexCode :=
  low_poly.comp heavy_poly.snd'.snd'

theorem cities_poly : ComputableInPolyTime cities contactCode nodeCode :=
  unmask_poly.comp heavy_poly.fst'

theorem firstCity_poly : ComputableInPolyTime firstCity contactCode encNat :=
  listGetD_binary (encA:=encNat) 0 cities_poly (const 0)

end
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.winnerEdge_poly
#print axioms Reservations.Paper.Cable.Pins.marked_poly
#print axioms Reservations.Paper.Cable.Pins.firstCity_poly
