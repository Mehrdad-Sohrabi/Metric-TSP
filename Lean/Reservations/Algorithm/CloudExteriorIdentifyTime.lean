import CloudExteriorIdentify
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
attribute [local irreducible] encRat encUnary encList encPair encBool encNat inside inward outward
    rest coordinate premium Event.restrict Event.imposeCount Event.prescribe
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {costs : α → List ℚ}
    {s ρ : α → ℚ} {P U : α → Cell} {a b : α → Pair} {z : α → State} {E : α → Event}

theorem Event.Runs.condition (h : Runs src E)
    (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hs : ComputableInPolyTime s src encRat) (hr : ComputableInPolyTime ρ src encRat)
    (ha : ComputableInPolyTime a src pairEnc) (hb : ComputableInPolyTime b src pairEnc)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode)
    (hz : ComputableInPolyTime z src stateEnc) :
    Runs src (fun w => (E w).condition (n w) (costs w) (s w) (ρ w)
      (a w) (b w) (P w) (U w) (z w)) := by
  have j := fst src pairEnc
  have e := snd src pairEnc
  have p := hp.comp j
  have u := hu.comp j
  have F := h.restrict (test:=fun w => inside (P w)) hn (inside_time p e)
    (unary_sub' (size_time (unary_add' hn (const 1)) hp) (const 1))
  have H := F.imposeCount (test:=fun w => outward (P w) (P w)) hn ha hb
    (outward_time p p e) hz.fst'
  have J := H.imposeCount (test:=fun w => outward (P w) (U w)) hn ha hb
    (outward_time p u e) (const 1)
  have K := J.restrict (test:=fun w => inside (rest (P w) (U w))) hn
    (inside_time (rest_time p u) e) hz.snd'.fst'
  have M := K.restrict (test:=fun w => inward (P w) (U w)) hn
    (inward_time p u e) hz.snd'.snd'.fst'
  have R := M.prescribe (f:=fun w => premium (n w) (costs w) (s w) (ρ w) (P w) (U w))
    (unary_mul' hn (const 1000000))
    (premium_time (hn.comp j) (hc.comp j) (hs.comp j) (hr.comp j) p u e) hz.snd'.snd'.snd'.fst'
  have S := R.prescribe (f:=fun w => coordinate (P w) (U w) true)
    (unary_mul' hn hn) (coordinate_time p u e true) hz.snd'.snd'.snd'.snd'.fst'
  exact S.prescribe (f:=fun w => coordinate (P w) (U w) false)
    (unary_mul' hn hn) (coordinate_time p u e false) hz.snd'.snd'.snd'.snd'.snd'

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Event.Runs.condition
