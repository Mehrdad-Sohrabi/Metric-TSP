import CloudThirdCodeUpperTime
import CloudThirdCodeWindow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bound for a fixed number of lower-mask tests -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair upperCode markWord xorBits
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {k : α → ℕ}
    {v a : α → Bits} {js : α → List Owner}

theorem windowCode_time (fuel : ℕ)
    (hp : ComputableInPolyTime p src bookEnc) (hk : ComputableInPolyTime k src encNat)
    (hv : ComputableInPolyTime v src nodeCode) (hjs : ComputableInPolyTime js src (encList ownEnc))
    (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun x => windowCode fuel (p x) (k x) (v x) (js x) (a x)) src encRat := by
  induction fuel generalizing js a with
  | zero =>
    simp only [windowCode]
    exact upperCode_time 40 hp hk hv ha (const 1)
  | succ d ih =>
    have head := listHeadDWithInput hjs (const default)
    have tail := (listTail ownEnc).comp hjs
    have n := hp.fst'.fst'
    have add := xorBits_poly.comp ((n.prod ha).prod (markWord_poly.comp (n.prod head)))
    have next := rat_div' (rat_add' (ih tail ha) (ih tail add)) (const 2)
    simp only [windowCode]
    exact ComputableInPolyTime.ite ((listIsEmpty' ownEnc).comp hjs)
      (upperCode_time 40 hp hk hv ha (const 1)) next

attribute [local irreducible] windowCode

theorem indicatorCode_time (fuel : ℕ)
    (hp : ComputableInPolyTime p src bookEnc) (hk : ComputableInPolyTime k src encNat)
    (hv : ComputableInPolyTime v src nodeCode) (hjs : ComputableInPolyTime js src (encList ownEnc)) :
    ComputableInPolyTime (fun x => indicatorCode fuel (p x) (k x) (v x) (js x)) src encRat :=
  windowCode_time fuel hp hk hv hjs (const [])
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.indicatorCode_time
