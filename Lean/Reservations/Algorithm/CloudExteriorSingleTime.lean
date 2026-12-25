import CloudExteriorSingle
import CloudExteriorMeasureTime
import CloudExteriorIdentifyTime
import CloudExteriorQuoteTime
import CloudExteriorRatesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 2050000
set_option maxRecDepth 9000
attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits
    Event.condition quote noHit oneHit states evaluatePrefix prefixEvent
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {xs costs : α → List ℚ}
    {D : α → Cells} {a b : α → Pair} {E : α → Event} {l : α → List Pair}
    {r : α → Line} {R : α → List Line} {counter : Counter}

abbrev lineEnc := encPair encRat (encPair nodeCode nodesCode)
abbrev singleEnc := encPair inputEnc (encPair (encList encRat) (encList lineEnc))
abbrev paramsEnc := encPair inputEnc (encPair (encList encRat)
  (encPair nodesCode (encPair (encPair encRat nodeCode) (encPair pairEnc pairEnc))))

theorem readPrice_time {p : α → Prices} (nine high : Bool)
    (hp : ComputableInPolyTime p src pricesEnc) :
    ComputableInPolyTime (fun i => readPrice nine high (p i)) src encRat := by
  cases nine <;> cases high
  · exact ratMin_time hp.fst' hp.snd'.fst'
  · exact hp.fst'
  all_goals exact hp.snd'.snd'

theorem readRate_time {p q : α → ℚ} (nine high : Bool)
    (hp : ComputableInPolyTime p src encRat) (hq : ComputableInPolyTime q src encRat) :
    ComputableInPolyTime (fun i => readRate nine high (p i) (q i)) src encRat := by
  cases nine <;> cases high
  exacts [hq,hp,const 0,const 1]

attribute [local irreducible] readRate readPrice
theorem termsFor_time (nine : Bool) :
    Terms.Effective paramsEnc nodeCode stateEnc (termsFor nine) := by
  constructor
  · intro β dst p u hp _
    exact states_time.comp hp.fst'.fst'
  · intro β dst p u hp hu high
    have n := hp.fst'.fst'
    have xs := hp.fst'.snd'
    have d := hp.snd'.snd'.fst'
    have b := hp.snd'.snd'.snd'.fst'.snd'
    exact readRate_time nine high (noHit_time n xs (const intensityQ) d b hu d)
      (oneHit_time n xs (const intensityQ) d b hu)
  · intro β dst p u z hp hu hz high
    have r := hp.snd'.snd'.snd'.fst'
    exact readPrice_time nine high (quote_time hp.fst'.fst' hp.fst'.snd' hp.snd'.fst'
      r.snd' hu r.fst' (const Column.rho) (const intensityQ) hz)
  intro β dst p u z A hp hu hz ha
  have r := hp.snd'.snd'.snd'.fst'
  have t := hp.snd'.snd'.snd'.snd'
  exact ha.condition hp.fst'.fst' hp.snd'.fst' r.fst' (const Column.rho)
    t.fst' t.snd' r.snd' hu hz

attribute [local irreducible] termsFor Terms.run
theorem bothPrices_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hd : ComputableInPolyTime D src nodesCode) (hl : ComputableInPolyTime l src bookEnc)
    (he : Event.Runs src E) (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc) (hr : ComputableInPolyTime r src lineEnc) :
    ComputableInPolyTime (fun w => bothPrices counter (n w) (xs w) (costs w)
      (D w) (l w) (E w) (a w) (b w) (r w)) src encRat := by
  have p := (hn.prod hx).prod (hc.prod (hd.prod ((hr.fst'.prod hr.snd'.fst').prod (ha.prod hb))))
  have h := fun nine => (termsFor_time nine).run_time time 21 p hn hl hr.snd'.snd' he
    (const (false,0))
  exact rat_add' (rat_mul' (const (1-Column.delta)) (rat_div' (h true) (const 9)))
    (rat_mul' (const Column.delta) (rat_div' (h false) (const 7)))

attribute [local irreducible] bothPrices
theorem singleBonus_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hl : ComputableInPolyTime l src bookEnc)
    (he : Event.Runs src E) (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc)
    (hr : ComputableInPolyTime R src (encList lineEnc)) :
    ComputableInPolyTime (fun w => singleBonus counter (n w) (xs w) (costs w)
      (l w) (E w) (a w) (b w) (R w)) src encRat := by
  have d := (ComputableInPolyTime.map (snd encRat (encPair nodeCode nodesCode)).fst').comp hr
  have j := fst src lineEnc
  have f := bothPrices_time time (hn.comp j) (hx.comp j) (hc.comp j) (d.comp j)
    (hl.comp j) (he.comp j) (ha.comp j) (hb.comp j) (snd src lineEnc)
  exact rationalSum_poly.comp (mapWithInput (f:=fun w => bothPrices counter (n w) (xs w)
    (costs w) (names (R w)) (l w) (E w) (a w) (b w)) hr f)

abbrev singleMomentEnc := encPair (encPair singleEnc bookEnc) encBits
attribute [local irreducible] singleBonus
theorem singleMoment_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (singleMoment counter) singleMomentEnc (encPair encRat encRat) := by
  have input := fst (encPair singleEnc bookEnc) encBits
  have n := input.fst'.fst'.fst'
  have xs := input.fst'.fst'.snd'
  have costs := input.fst'.snd'.fst'
  have R := input.fst'.snd'.snd'
  have l := input.snd'
  have s := snd (encPair singleEnc bookEnc) encBits
  have z := fst (encPair singleMomentEnc pairEnc) pairEnc
  have j := z.fst'
  have a := z.snd'
  have b := snd (encPair singleMomentEnc pairEnc) pairEnc
  have e := prefix_time (n.comp j) a b (s.comp j)
  have r := singleBonus_time time (n.comp j) (xs.comp j) (costs.comp j) (l.comp j) e a b (R.comp j)
  exact evaluatePrefix_time time (reward:=fun p a b =>
    singleBonus counter p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.2
      (prefixEvent p.1.1.1.1 a b p.2) a b p.1.1.2.2) n xs costs l s r

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.singleMoment_time
