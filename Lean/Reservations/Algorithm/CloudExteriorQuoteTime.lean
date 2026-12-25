import CloudExteriorQuote
import CloudExteriorAlternatesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1850000
set_option maxRecDepth 8800
attribute [local irreducible] encRat encUnary encList encPair encBool encNat entry
    alternative childWeight rest size
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {xs costs : α → List ℚ}
    {s ρ lam : α → ℚ} {P U : α → Cell} {z : α → State}

abbrev pricesEnc := encPair encRat (encPair encRat encRat)

theorem shortage_time (hn : ComputableInPolyTime n src encUnary)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode)
    (hz : ComputableInPolyTime z src stateEnc) :
    ComputableInPolyTime (fun w => shortage (n w) (P w) (U w) (z w)) src encUnary :=
  unary_sub' (unary_sub' (size_time (unary_add' hn (const 1)) (rest_time hp hu))
    (const 1)) hz.snd'.fst'

theorem excessValue_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hs : ComputableInPolyTime s src encRat) (hr : ComputableInPolyTime ρ src encRat)
    (hz : ComputableInPolyTime z src stateEnc) :
    ComputableInPolyTime (fun w => excessValue (n w) (costs w) (s w) (ρ w) (z w))
      src encRat :=
  ratMin_time (rat_sub' (entry_time hn hc hz.snd'.snd'.snd'.snd') hs) (rat_mul' hs hr)

theorem premiumValue_time (hs : ComputableInPolyTime s src encRat)
    (hr : ComputableInPolyTime ρ src encRat)
    (hz : ComputableInPolyTime z src stateEnc) :
    ComputableInPolyTime (fun w => premiumValue (s w) (ρ w) (z w)) src encRat :=
  rat_mul' (rat_natCast.comp (unary_to_binary.comp hz.snd'.snd'.snd'.fst'))
    (rat_div' (rat_mul' hs hr) (const 1000000))

attribute [local irreducible] shortage excessValue premiumValue
theorem quote_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode)
    (hs : ComputableInPolyTime s src encRat) (hr : ComputableInPolyTime ρ src encRat)
    (hl : ComputableInPolyTime lam src encRat)
    (hz : ComputableInPolyTime z src stateEnc) :
    ComputableInPolyTime (fun w => quote (n w) (xs w) (costs w) (P w) (U w)
      (s w) (ρ w) (lam w) (z w)) src pricesEnc := by
  have f := childWeight_time hn hx hp hu
  have k := rat_natCast.comp (unary_to_binary.comp (shortage_time hn hp hu hz))
  have d := excessValue_time hn hc hs hr hz
  have t := premiumValue_time hs hr hz
  have b := rat_mul' (rat_add' hs d) f
  have u := rat_mul' hs f
  have m := rat_mul' (rat_mul' (rat_mul' (const 4) hs) hr) k
  have q := alternative_time hn hx hc hp hu hs hr hl (rat_add' u d)
  have r := alternative_time hn hx hc hp hu hs hr hl (rat_sub' u m)
  have one := decide_eq' hz.snd'.snd'.fst' (const 1)
  have two := rat_mul' (rat_mul' (const 2) hs) f
  have g := ratMax_time (const 0) (rat_add' (rat_sub' two m) (rat_mul' (const 2) t))
  have j := rat_mul' (const 2) (ratMax_time (const 0)
    (rat_mul' hs (rat_sub' f (rat_mul' (rat_mul' (const 2) hr) k))))
  exact (ite_decide one (rat_add' b q) g).prod ((ite_decide one b r).prod j)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.quote_time
