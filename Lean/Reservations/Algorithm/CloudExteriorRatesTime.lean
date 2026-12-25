import CloudExteriorRates
import CloudExteriorSparseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1900000
set_option maxRecDepth 8800
attribute [local irreducible] encRat encUnary encList encPair encBool encNat entry
    inside outward contained
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {xs : α → List ℚ}
    {D R : α → Cells} {e : α → Pair} {lam : α → ℚ} {P U Q : α → Cell}

theorem proper_time (hn : ComputableInPolyTime n src encUnary)
    (hp : ComputableInPolyTime P src nodeCode) (hq : ComputableInPolyTime Q src nodeCode) :
    ComputableInPolyTime (fun w => proper (n w) (P w) (Q w)) src encBool :=
  bool_and' (contained_poly.comp (hn.prod (hp.prod hq)))
    (bool_not.comp (contained_poly.comp (hn.prod (hq.prod hp))))

theorem without_time (hn : ComputableInPolyTime n src encUnary)
    (hd : ComputableInPolyTime D src nodesCode) (hq : ComputableInPolyTime Q src nodeCode) :
    ComputableInPolyTime (fun w => without (n w) (D w) (Q w)) src nodesCode := by
  have j := fst src nodeCode
  have b := snd src nodeCode
  have t := contained_poly.comp ((hn.comp j).prod (b.prod (hq.comp j)))
  have u := contained_poly.comp ((hn.comp j).prod ((hq.comp j).prod b))
  exact filterWith (bool_not.comp (bool_and' t u)) id' hd

attribute [local irreducible] proper without
theorem owns_time (hn : ComputableInPolyTime n src encUnary)
    (hd : ComputableInPolyTime D src nodesCode) (hq : ComputableInPolyTime Q src nodeCode)
    (he : ComputableInPolyTime e src pairEnc) :
    ComputableInPolyTime (fun w => owns (n w) (D w) (Q w) (e w)) src encBool := by
  have j := fst src nodeCode
  have b := snd src nodeCode
  have t := proper_time (hn.comp j) b (hq.comp j)
  have m := inside_time b (he.comp j)
  have l := filterWith (bool_and' t m) id' hd
  exact bool_and' (inside_time hq he) ((listIsEmpty' nodeCode).comp l)

attribute [local irreducible] owns
theorem risk_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hl : ComputableInPolyTime lam src encRat)
    (hd : ComputableInPolyTime D src nodesCode) (hp : ComputableInPolyTime P src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode) (hq : ComputableInPolyTime Q src nodeCode) :
    ComputableInPolyTime (fun w => risk (n w) (xs w) (lam w) (D w) (P w) (U w) (Q w))
      src encRat := by
  have j := fst src pairEnc
  have e := snd src pairEnc
  have m := unary_add' hn (const 1)
  have ok := bool_and' (owns_time (m.comp j) (hd.comp j) (hq.comp j) e)
    (outward_time (hp.comp j) (hu.comp j) e)
  have g := ok.ite (entry_time (hn.comp j) (hx.comp j) e) (const 0)
  have z := rationalSum_poly.comp (mapWithInput (f:=fun w e =>
    if contribution (n w) (D w) (P w) (U w) (Q w) e then entry (n w) (xs w) e else 0)
    (pairs_poly.comp m) g)
  exact (proper_time m hp hq).ite
    (ratMin_time (const 1) (ratMax_time (const 0) (rat_mul' hl z))) (const 0)

theorem nonnegProd_time : ComputableInPolyTime nonnegProd (encList encRat) encRat := by
  refine (rat_div' (rat_natCast.comp (binary_prod.comp
    (ComputableInPolyTime.map (intBin_toNat.comp rat_num))))
    (rat_natCast.comp (binary_prod.comp (ComputableInPolyTime.map rat_den)))).of_enc_eq ?_
  intro S
  simp only [Function.comp_apply,nonnegProd,Nat.cast_list_prod,List.map_map,Function.comp_def]

attribute [local irreducible] risk nonnegProd
theorem noHit_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hl : ComputableInPolyTime lam src encRat)
    (hd : ComputableInPolyTime D src nodesCode) (hp : ComputableInPolyTime P src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode)
    (hr : ComputableInPolyTime R src nodesCode) :
    ComputableInPolyTime (fun w => noHit (n w) (xs w) (lam w) (D w) (P w) (U w) (R w))
      src encRat := by
  have j := fst src nodeCode
  have r := risk_time (hn.comp j) (hx.comp j) (hl.comp j) (hd.comp j)
    (hp.comp j) (hu.comp j) (snd src nodeCode)
  exact nonnegProd_time.comp (mapWithInput (f:=fun w Q =>
    1-risk (n w) (xs w) (lam w) (D w) (P w) (U w) Q) hr (rat_sub' (const 1) r))

attribute [local irreducible] noHit
theorem oneHit_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hl : ComputableInPolyTime lam src encRat)
    (hd : ComputableInPolyTime D src nodesCode) (hp : ComputableInPolyTime P src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => oneHit (n w) (xs w) (lam w) (D w) (P w) (U w))
      src encRat := by
  have j := fst src nodeCode
  have b := snd src nodeCode
  have r := risk_time (hn.comp j) (hx.comp j) (hl.comp j) (hd.comp j)
    (hp.comp j) (hu.comp j) b
  have rem := without_time (unary_add' (hn.comp j) (const 1)) (hd.comp j) b
  have t := noHit_time (hn.comp j) (hx.comp j) (hl.comp j) (hd.comp j)
    (hp.comp j) (hu.comp j) rem
  exact rationalSum_poly.comp (mapWithInput (f:=fun w Q =>
    risk (n w) (xs w) (lam w) (D w) (P w) (U w) Q *
      noHit (n w) (xs w) (lam w) (D w) (P w) (U w) (without (n w+1) (D w) Q))
    hd (rat_mul' r t))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.oneHit_time
