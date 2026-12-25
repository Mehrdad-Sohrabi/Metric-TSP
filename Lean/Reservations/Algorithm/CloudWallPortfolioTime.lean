import CloudWallPortfolio
import CloudWallSiteTime
import CloudWallStageTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Runtime for the public ordered price vector and its two site filters -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Flex Flex.Measure Cable Cable.OldRows
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800

abbrev portfolioCode :=
  encPair (encPair fullCode linksCode) (encPair samplesCode traceCode)
abbrev siteCode := encPair portfolioCode sampleCode
abbrev portfolioQueryCode := encPair siteCode evaluationCode

section
attribute [local irreducible] encPair encList encUnary encNat encRat encBool threshold surplus amounts
attribute [local irreducible] trialRate primaryExcess secondaryExcess OldRows.lower quotation

theorem quoteAt_poly :
    ComputableInPolyTime (fun p : (Portfolio × Sample) × Evaluation =>
      quoteAt p.1.1 p.1.2 p.2) portfolioQueryCode amountCode := by
  have p := fst siteCode evaluationCode
  have g := snd siteCode evaluationCode
  have v := p.fst'.fst'.fst'
  have f := g.fst'.snd'
  have h := ((p.fst'.snd'.fst'.prod p.snd').prod f).prod (p.fst'.fst'.snd'.prod v)
  have s := surplus_poly.comp h
  have e := rat_add' (primaryExcess_poly.comp g) (secondaryExcess_poly.comp g)
  have q := quotation_poly.comp (v.prod (p.snd'.prod f))
  have u := (trialRate_poly.comp g).prod (e.prod s)
  exact amounts_poly.comp (q.prod u)

theorem rowAt_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => rowAt p.1 p.2)
      siteCode viewCode := by
  have p := fst portfolioCode sampleCode
  have s := snd portfolioCode sampleCode
  have g := listGetD_binary (encA:=evaluationCode) default p.snd'.snd' s.fst'.fst'.fst'
  have w := (p.fst'.fst'.prod p.snd'.fst').prod s
  exact g.prod (OldRows.lower_poly.comp (w.prod (threshold_poly.comp g)))

attribute [local irreducible] record rowAt quoteAt twin

theorem ledger_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => ledger p.1 p.2)
      siteCode recordCode := by
  have p := fst portfolioCode sampleCode
  have g := rowAt_poly.fst'
  have u := p.snd'.snd'
  have t := twin_poly.comp (u.prod g)
  have q := quoteAt_poly.comp ((id' (encIn:=siteCode)).prod g)
  exact record_poly.comp ((u.prod rowAt_poly).prod (t.prod q))

attribute [local irreducible] ledger price focused

theorem amountAt_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => amountAt p.1 p.2)
      siteCode encRat := price_poly.comp ledger_poly

attribute [local irreducible] amountAt

theorem active_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => active p.1 p.2)
      siteCode encBool := rat_lt' (const 0) amountAt_poly

attribute [local irreducible] active

theorem loose_poly :
    ComputableInPolyTime (fun p : Portfolio × Sample => loose p.1 p.2)
      siteCode encBool :=
  bool_and' active_poly (bool_not.comp (focused_poly.comp rowAt_poly))

attribute [local irreducible] loose

theorem pickIds_poly (t : Portfolio → Sample → Bool)
    (ht : ComputableInPolyTime (fun p : Portfolio × Sample => t p.1 p.2) siteCode encBool) :
    ComputableInPolyTime (fun p => pickIds p t) portfolioCode nodeCode := by
  have p := id' (encIn:=portfolioCode)
  have rows := filterWith ht p p.snd'.fst'
  exact (ComputableInPolyTime.map (id' (encIn:=sampleCode)).fst'.fst'.fst').comp rows

theorem positiveIds_poly : ComputableInPolyTime positiveIds portfolioCode nodeCode :=
  pickIds_poly active active_poly

theorem looseIds_poly : ComputableInPolyTime looseIds portfolioCode nodeCode :=
  pickIds_poly loose loose_poly

theorem prices_poly : ComputableInPolyTime prices portfolioCode SmallCut.ratListEnc :=
  mapWith amountAt_poly id' (id' (encIn:=portfolioCode)).snd'.fst'
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.prices_poly
#print axioms Reservations.Paper.Due.positiveIds_poly
#print axioms Reservations.Paper.Due.looseIds_poly
