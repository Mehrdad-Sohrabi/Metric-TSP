import CloudExteriorBid
import CloudExteriorPaintTime
import CloudExteriorRatesTime
import CloudFlexPoleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut Paper.Proposals
set_option maxHeartbeats 1580000
set_option maxRecDepth 8300

abbrev bidEnc := encPair pairEnc (encPair nodeCode (encPair nodeCode (encPair nodeCode nodeCode)))
abbrev bidsEnc := encList bidEnc

attribute [local irreducible] encRat encUnary encList encPair encBool encNat
  proper inside bridge inward outward prize size equalCity
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {es : α → List Pair}
  {xs : α → List ℚ} {P I U V : α → Cell} {z : α → Scored} {K : α → List Scored}
  {W : α → List Bid}

theorem occurs_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime es src bookEnc)
    (hp : ComputableInPolyTime P src nodeCode) (hi : ComputableInPolyTime I src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode) (hv : ComputableInPolyTime V src nodeCode) :
    ComputableInPolyTime (fun i => occurs (n i) (es i) (P i) (I i) (U i) (V i)) src encBool := by
  have j := fst src pairEnc
  have e := snd src pairEnc
  have a := (length_list pairEnc).comp (filterWith (inside_time (hp.comp j) e) id' hl)
  have b := (length_list pairEnc).comp (filterWith (inside_time (hi.comp j) e) id' hl)
  have c := (length_list pairEnc).comp (filterWith (bridge_time (hv.comp j) (hi.comp j) e) id' hl)
  have d := (length_list pairEnc).comp (filterWith (inward_time (hp.comp j) (hu.comp j) e) id' hl)
  have f := (length_list pairEnc).comp (filterWith (outward_time (hp.comp j) (hu.comp j) e) id' hl)
  have p := decide_eq' a (unary_sub' (size_time hn hp) (const 1))
  have i := decide_eq' b (unary_sub' (size_time hn hi) (const 1))
  exact bool_and' (bool_and' (bool_and' (bool_and' p i) (decide_eq' c (const 1)))
    (decide_eq' d (const 1))) (decide_eq' f (const 1))

attribute [local irreducible] occurs
theorem selectPole_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime es src bookEnc) (hz : ComputableInPolyTime z src scoredCode) :
    ComputableInPolyTime (fun i => selectPole (n i) (es i) (z i)) src nodeCode := by
  have p := hz.snd'
  have t := p.snd'.snd'.snd'
  exact (occurs_time hn hl p.fst' p.snd'.fst' t.fst' t.snd').ite t.fst' t.snd'

attribute [local irreducible] selectPole
theorem positive_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime es src bookEnc) (hx : ComputableInPolyTime xs src (encList encRat))
    (hz : ComputableInPolyTime z src scoredCode) :
    ComputableInPolyTime (fun i => positive (n i) (es i) (xs i) (z i)) src encBool := by
  have p := hz.snd'
  have t := p.snd'.snd'.snd'
  have a := occurs_time hn hl p.fst' p.snd'.fst' t.fst' t.snd'
  have b := occurs_time hn hl p.fst' p.snd'.fst' t.snd' t.fst'
  have r := prize_poly.comp (((hn.prod hx).prod hz).prod (selectPole_time hn hl hz))
  exact bool_and' (bool_or' a b) (rat_lt' (const 0) r)

theorem offer_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime es src bookEnc) (hz : ComputableInPolyTime z src scoredCode) :
    ComputableInPolyTime (fun i => offer (n i) (es i) (z i)) src bidEnc := by
  have p := hz.snd'
  have u := selectPole_time hn hl hz
  have j := fst src pairEnc
  have l := filterWith (inward_time (p.fst'.comp j) (u.comp j) (snd src pairEnc)) id' hl
  exact (listHeadDWithInput l (const (0,0))).prod
    (p.fst'.prod (u.prod (p.snd'.fst'.prod p.snd'.snd'.fst')))

attribute [local irreducible] offer positive
theorem bids_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime es src bookEnc) (hx : ComputableInPolyTime xs src (encList encRat))
    (hk : ComputableInPolyTime K src (encList scoredCode)) :
    ComputableInPolyTime (fun i => bids (n i) (es i) (xs i) (K i)) src bidsEnc := by
  have j := fst src scoredCode
  have z := snd src scoredCode
  have good := positive_time (hn.comp j) (hl.comp j) (hx.comp j) z
  exact mapWith (offer_time (hn.comp j) (hl.comp j) z) id' (filterWith good id' hk)

theorem conflict_time :
    ComputableInPolyTime (fun p : (ℕ × Bid) × Bid => conflict p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary bidEnc) bidEnc) encBool := by
  have a := fst (encPair encUnary bidEnc) bidEnc
  have b := snd (encPair encUnary bidEnc) bidEnc
  have n := a.fst'
  have v := a.snd'.snd'
  have same := equalCity_poly.comp ((n.prod b.snd'.fst').prod v.snd'.snd'.snd')
  have linked := outward_time v.fst' v.snd'.fst' b.fst'
  exact bool_and' (proper_time n v.fst' b.snd'.fst') (bool_or' same linked)

theorem eligible_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime W src bidsEnc) :
    ComputableInPolyTime (fun i => eligible (n i) (W i)) src (encList bidsEnc) :=
  (Paint.groups_time conflict_time).comp (hn.prod hw)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.bids_time
#print axioms Reservations.Exterior.Code.eligible_time
