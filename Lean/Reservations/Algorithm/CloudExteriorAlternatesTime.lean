import CloudExteriorAlternates
import CloudExteriorSparseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut Paper.Proposals
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500
attribute [local irreducible] encRat encUnary encList encPair encBool encNat entry
    inward Paper.Proposals.crossing Paper.Proposals.minus
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {xs costs : α → List ℚ}
    {s ρ lam a x c z : α → ℚ} {P U : α → Cell}

theorem childWeight_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => childWeight (n w) (xs w) (P w) (U w)) src encRat := by
  have m := unary_add' hn (const 1)
  have out := minus_poly.comp (m.prod hp)
  exact rat_sub' (const 1) (crossing_poly.comp ((m.prod hx).prod (hu.prod out)))

theorem internalSum_time {g : α → Pair → ℚ}
    (hn : ComputableInPolyTime n src encUnary)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode)
    (hg : ComputableInPolyTime (fun p : α × Pair => g p.1 p.2) (encPair src pairEnc) encRat) :
    ComputableInPolyTime (fun w => internalSum (n w) (P w) (U w) (g w)) src encRat := by
  have j := fst src pairEnc
  have hit := inward_time (hp.comp j) (hu.comp j) (snd src pairEnc)
  exact rationalSum_poly.comp (mapWithInput
    (f:=fun w e => if inward (P w) (U w) e then g w e else 0)
    (pairs_poly.comp (unary_add' hn (const 1))) (hit.ite hg (const 0)))

theorem offered_time (hs : ComputableInPolyTime s src encRat)
    (hr : ComputableInPolyTime ρ src encRat) (hc : ComputableInPolyTime c src encRat) :
    ComputableInPolyTime (fun w => offered (s w) (ρ w) (c w)) src encBool :=
  bool_and' (rat_le' hs hc) (rat_lt' hc (rat_mul' (rat_add' (const 1) hr) hs))

attribute [local irreducible] internalSum offered

theorem labelReward_time (hs : ComputableInPolyTime s src encRat)
    (hr : ComputableInPolyTime ρ src encRat) (hl : ComputableInPolyTime lam src encRat)
    (hz : ComputableInPolyTime z src encRat) (ha : ComputableInPolyTime a src encRat)
    (hx : ComputableInPolyTime x src encRat) (hc : ComputableInPolyTime c src encRat) :
    ComputableInPolyTime (fun w => labelReward (s w) (ρ w) (lam w) (z w) (a w) (x w) (c w))
      src encRat := by
  have p := rat_div' (rat_mul' (ratMin_time (const 1) (rat_mul' hl hz)) hx) hz
  exact rat_mul' ((offered_time hs hr hc).ite p (const 0))
    (ratMax_time (const 0) (rat_sub' ha (rat_sub' hc hs)))

theorem denominatorFor_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode)
    (hs : ComputableInPolyTime s src encRat) (hr : ComputableInPolyTime ρ src encRat) :
    ComputableInPolyTime (fun w => denominatorFor (n w) (xs w) (costs w)
      (P w) (U w) (s w) (ρ w)) src encRat := by
  have j := fst src pairEnc
  have e := snd src pairEnc
  have cost := entry_time (hn.comp j) (hc.comp j) e
  have choice := offered_time (hs.comp j) (hr.comp j) cost
  exact internalSum_time (g:=fun w p => if offered (s w) (ρ w)
      (entry (n w) (costs w) p) then entry (n w) (xs w) p else 0)
    hn hp hu (choice.ite (entry_time (hn.comp j) (hx.comp j) e) (const 0))

attribute [local irreducible] labelReward denominatorFor
theorem alternative_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode)
    (hs : ComputableInPolyTime s src encRat) (hr : ComputableInPolyTime ρ src encRat)
    (hl : ComputableInPolyTime lam src encRat) (ha : ComputableInPolyTime a src encRat) :
    ComputableInPolyTime (fun w => alternative (n w) (xs w) (costs w) (P w) (U w)
      (s w) (ρ w) (lam w) (a w)) src encRat := by
  have j := fst src pairEnc
  have e := snd src pairEnc
  have denom := denominatorFor_time hn hx hc hp hu hs hr
  have val := labelReward_time (hs.comp j) (hr.comp j) (hl.comp j) (denom.comp j)
    (ha.comp j) (entry_time (hn.comp j) (hx.comp j) e) (entry_time (hn.comp j) (hc.comp j) e)
  exact internalSum_time (g:=fun w p => labelReward (s w) (ρ w) (lam w)
    (denominatorFor (n w) (xs w) (costs w) (P w) (U w) (s w) (ρ w))
    (a w) (entry (n w) (xs w) p) (entry (n w) (costs w) p)) hn hp hu val

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.alternative_time
