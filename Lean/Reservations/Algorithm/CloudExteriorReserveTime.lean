import CloudExteriorReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 2100000
set_option maxRecDepth 9100
attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits
    Event.condition quote noHit oneHit states prefixEvent frozen
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {xs costs : α → List ℚ}
    {D R : α → Cells} {P U : α → Cell} {F : α → List Pair}
    {r : α → Line} {rr : α → List Line} {counter : Counter} {g : α → Single} {s : α → List Bool}

abbrev tailDataEnc := encPair paramsEnc (encPair nodesCode bookEnc)

theorem laterHit_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hd : ComputableInPolyTime D src nodesCode) (hp : ComputableInPolyTime P src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode) (hr : ComputableInPolyTime R src nodesCode) :
    ComputableInPolyTime (fun w => laterHit (n w) (xs w) intensityQ (D w) (P w) (U w) (R w))
      src encRat := by
  have j := fst src nodeCode
  have b := snd src nodeCode
  have riskQ := risk_time (hn.comp j) (hx.comp j) (const intensityQ) (hd.comp j)
    (hp.comp j) (hu.comp j) b
  have rem := without_time (unary_add' (hn.comp j) (const 1)) (hr.comp j) b
  have t := noHit_time (hn.comp j) (hx.comp j) (const intensityQ) (hd.comp j)
    (hp.comp j) (hu.comp j) rem
  exact rationalSum_poly.comp (mapWithInput (f:=fun w Q =>
    risk (n w) (xs w) intensityQ (D w) (P w) (U w) Q *
      noHit (n w) (xs w) intensityQ (D w) (P w) (U w) (without (n w+1) (R w) Q))
    hr (rat_mul' riskQ t))

theorem adjusted_time {a b : α → ℚ} (high : Bool)
    (hk : ComputableInPolyTime n src encUnary) (ha : ComputableInPolyTime a src encRat)
    (hb : ComputableInPolyTime b src encRat) :
    ComputableInPolyTime (fun i => adjusted (n i) high (a i) (b i)) src encRat := by
  have z := decide_eq' hk (const 0)
  have o := decide_eq' hk (const 1)
  cases high
  · exact ite_decide z hb (ite_decide o ha (const 0))
  exact ite_decide z ha (ite_decide o (const 0) (const 0))

attribute [local irreducible] adjusted laterHit
theorem continuing_time : Terms.Effective tailDataEnc nodeCode stateEnc continuing := by
  constructor
  · intro β dst p u hp hu
    exact (termsFor_time false).states hp.fst' hu
  · intro β dst p u hp hu high
    have n := hp.fst'.fst'.fst'
    have xs := hp.fst'.fst'.snd'
    have d := hp.fst'.snd'.snd'.fst'
    have parent := hp.fst'.snd'.snd'.snd'.fst'.snd'
    have remaining := hp.snd'.fst'
    have j := fst dst pairEnc
    have test := outward_time (parent.comp j) (hu.comp j) (snd dst pairEnc)
    have number := (length_list pairEnc).comp (filterWith test id' hp.snd'.snd')
    exact adjusted_time high number (noHit_time n xs (const intensityQ) d parent hu remaining)
      (laterHit_time n xs d parent hu remaining)
  · intro β dst p u z hp hu hz high
    exact (termsFor_time false).price hp.fst' hu hz high
  intro β dst p u z A hp hu hz ha
  exact (termsFor_time false).refine hp.fst' hu hz ha

attribute [local irreducible] continuing Terms.run

theorem names_time (h : ComputableInPolyTime rr src (encList lineEnc)) :
    ComputableInPolyTime (fun w => names (rr w)) src nodesCode :=
  (ComputableInPolyTime.map (snd encRat (encPair nodeCode nodesCode)).fst').comp h

theorem continuation_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    (hg : ComputableInPolyTime g src singleEnc) (hs : ComputableInPolyTime s src encBits)
    (hR : ComputableInPolyTime R src nodesCode) (hF : ComputableInPolyTime F src bookEnc)
    (hr : ComputableInPolyTime r src lineEnc) :
    ComputableInPolyTime (fun w => continuation counter (g w) (s w) (R w) (F w) (r w))
      src encRat := by
  have hn := hg.fst'.fst'
  have h := frozen_time hn hs
  have roots := (root_time hn hs 0).prod (root_time hn hs 1)
  have p := hg.fst'.prod (hg.snd'.fst'.prod ((names_time hg.snd'.snd').prod
    ((hr.fst'.prod hr.snd'.fst').prod roots)))
  exact rat_div' (continuing_time.run_time time 21 (p.prod (hR.prod hF)) hn
    (const []) hr.snd'.snd' h (const (false,0))) (h.mass time hn (const []))

attribute [local irreducible] continuation
theorem reserve_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    (hg : ComputableInPolyTime g src singleEnc) (hs : ComputableInPolyTime s src encBits)
    (hR : ComputableInPolyTime rr src (encList lineEnc)) (hF : ComputableInPolyTime F src bookEnc) :
    ComputableInPolyTime (fun w => reserve counter (g w) (s w) (rr w) (F w)) src encRat := by
  have j := fst src lineEnc
  have f := continuation_time time (hg.comp j) (hs.comp j) ((names_time hR).comp j)
    (hF.comp j) (snd src lineEnc)
  exact rationalSum_poly.comp (mapWithInput
    (f:=fun w => continuation counter (g w) (s w) (names (rr w)) (F w)) hR f)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.reserve_time
