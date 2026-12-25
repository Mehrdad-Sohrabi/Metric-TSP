import CloudJointSource
import CloudJointMarketTime
import CloudKeepPortionTime
import CloudJointParityTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for the quotient purchase from edge vectors -/
namespace Reservations.Paper.Cable.Market
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP SmallCut
set_option maxHeartbeats 2300000
set_option maxRecDepth 8100

abbrev supplyCode := encPair localCode nodesCode
abbrev sourceCode := encPair localCode positionCode
abbrev studyCode := encPair localCode nodeCode

section
attribute [local irreducible] encBits encRat encNat encUnary encList encPair edgePairs edgeEntry

theorem mask_poly : ComputableInPolyTime (fun p : ℕ × City => mask p.1 p.2)
    (encPair encUnary nodeCode) encBits := by
  have test := contains (fst nodeCode encNat) (snd nodeCode encNat)
  exact listToBits.comp (mapWith test (snd encUnary nodeCode)
    (binary_range.comp (fst encUnary nodeCode)))

theorem outside_poly :
    ComputableInPolyTime (fun p : PaidRow × Index => outside p.1 p.2)
      (encPair paidCode positionCode) encBool := by
  have cities := (fst paidCode positionCode).snd'.fst'
  have p := snd paidCode positionCode
  have e := (unary_to_binary.comp p.fst').prod (unary_to_binary.comp p.snd')
  exact bool_and' (hit_poly.comp (cities.prod e)) (bool_not.comp acrossRow_poly)

theorem contribution_poly :
    ComputableInPolyTime (fun p : Survey × Index => contribution p.1.1 p.1.2 p.2)
      sourceCode encRat := by
  have p := fst localCode positionCode
  have e := snd localCode positionCode
  have x := SmallCut.edge_poly p.fst'.fst' p.fst'.snd'.snd' e.fst' e.snd'
  exact ite' (outside_poly.comp (p.snd'.prod e)) x (const 0)

theorem measure_poly :
    ComputableInPolyTime (fun p : Survey => measure p.1 p.2) localCode encRat := by
  have pairs := SmallCut.pairs_poly.comp (fst fullCode paidCode).fst'
  exact rat_sub' (const 1) (rationalSum_poly.comp (mapWith contribution_poly id' pairs))

theorem passing_poly :
    ComputableInPolyTime (fun p : Survey × Index => passing p.1.1 p.1.2 p.2)
      sourceCode encBool := by
  have p := fst localCode positionCode
  have e := snd localCode positionCode
  have c := SmallCut.edge_poly p.fst'.fst' p.fst'.snd'.fst' e.fst' e.snd'
  exact bool_and' (acrossRow_poly.comp (p.snd'.prod e)) (rat_lt' c p.snd'.fst')

theorem quoteAt_poly :
    ComputableInPolyTime (fun p : Vectors × Index => quoteAt p.1 p.2)
      (encPair fullCode positionCode) quoteCode := by
  have p := fst fullCode positionCode
  have e := snd fullCode positionCode
  have c := SmallCut.edge_poly p.fst' p.snd'.fst' e.fst' e.snd'
  exact c.prod ((unary_to_binary.comp e.fst').prod (unary_to_binary.comp e.snd'))

attribute [local irreducible] mask contribution measure passing quoteAt

theorem prices_poly :
    ComputableInPolyTime (fun p : Survey => priceList p.1 p.2)
      localCode quotesCode := by
  have vectors := fst fullCode paidCode
  have pairs := SmallCut.pairs_poly.comp vectors.fst'
  exact mapWith quoteAt_poly vectors (filterWith passing_poly id' pairs)

theorem bid_poly : ComputableInPolyTime bid localCode offerCode := by
  have n := (fst fullCode paidCode).fst'
  have u := (snd fullCode paidCode).snd'.fst'
  exact (mask_poly.comp (n.prod u)).prod (measure_poly.prod prices_poly)

attribute [local irreducible] bid

theorem examine_poly : ComputableInPolyTime (fun p : Survey × City => examine p.1 p.2)
    studyCode lineCode := by
  have s := fst localCode nodeCode
  have r := snd localCode nodeCode
  have left := bid_poly.comp
    (s.fst'.prod (s.snd'.fst'.prod (s.snd'.snd'.fst'.prod r)))
  have right := bid_poly.comp
    (s.fst'.prod (s.snd'.fst'.prod (s.snd'.snd'.snd'.prod r)))
  exact (mask_poly.comp (s.fst'.fst'.prod r)).prod (left.prod right)

theorem orderFrom_poly : ComputableInPolyTime orderFrom supplyCode saleCode :=
  buy_poly.comp (mapWith examine_poly (fst localCode nodesCode) (snd localCode nodesCode))

end
end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.orderFrom_poly
