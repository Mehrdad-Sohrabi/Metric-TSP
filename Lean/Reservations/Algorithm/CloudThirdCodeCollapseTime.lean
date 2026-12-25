import CloudThirdCodeCollapse
import CloudThirdCodeGateTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Compiling the bounded-depth translate recursion -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair shiftSlot slotWord
  nonslotCode settled gateCode inSpan indicatorCode leadCode
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {k : α → ℕ}
    {v a d : α → Bits} {i : α → Owner} {js : α → List Owner}
    {q : α → ℚ} {f : α → Owner → ℚ}

theorem trimCode_time (b : Bool) (hp : ComputableInPolyTime p src bookEnc)
    (ha : ComputableInPolyTime a src nodeCode) (hi : ComputableInPolyTime i src ownEnc)
    (hq : ComputableInPolyTime q src encRat) :
    ComputableInPolyTime (fun x => trimCode (p x) (a x) (i x) b (q x)) src encRat :=
  ComputableInPolyTime.ite (nonslotCode_time hp (shiftSlot_time hp.fst'.fst' ha hi (const (!b))))
    hq (const 0)

theorem wrapCode_time (fuel : ℕ)
    (hp : ComputableInPolyTime p src bookEnc) (hk : ComputableInPolyTime k src encNat)
    (hv : ComputableInPolyTime v src nodeCode) (hd : ComputableInPolyTime d src nodeCode)
    (hjs : ComputableInPolyTime js src (encList ownEnc)) (ha : ComputableInPolyTime a src nodeCode)
    (hf : ComputableInPolyTime (fun x => f x (leadCode (p x) (a x)).2) src encRat) :
    ComputableInPolyTime
      (fun x => wrapCode fuel (p x) (k x) (v x) (d x) (js x) (a x) (f x)) src encRat := by
  have z := leadCode_time hp ha
  have pins : ComputableInPolyTime (fun x => if inSpan (p x) (k x) (v x) (d x) (a x) then (1:ℚ) else 0) src encRat := ComputableInPolyTime.ite (inSpan_time hp hk hv hd ha) (const 1) (const 0)
  have base := rat_mul' pins (indicatorCode_time fuel hp hk hv hjs)
  have more := (cons ownEnc).comp (z.snd'.prod hjs)
  have cost := rat_mul' (const (1/2)) (indicatorCode_time (fuel+1) hp hk hv more)
  have hit := ComputableInPolyTime.ite (nonslotCode_time hp ha) hf cost
  exact ComputableInPolyTime.ite (settled_time hk ha) base
    (ComputableInPolyTime.ite z.fst' hit (const 0))

attribute [local irreducible] wrapCode trimCode

theorem collapseCode_time (depth fuel : ℕ)
    (hp : ComputableInPolyTime p src bookEnc) (hk : ComputableInPolyTime k src encNat)
    (hv : ComputableInPolyTime v src nodeCode) (hd : ComputableInPolyTime d src nodeCode)
    (hjs : ComputableInPolyTime js src (encList ownEnc)) (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime
      (fun x => collapseCode depth fuel (p x) (k x) (v x) (d x) (js x) (a x)) src encRat := by
  induction depth generalizing fuel js a with
  | zero =>
    simp only [collapseCode]
    apply wrapCode_time fuel hp hk hv hd hjs ha
    have lead := (leadCode_time hp ha).snd'
    have more := (cons ownEnc).comp (lead.prod hjs)
    exact rat_mul' (gateCode_time hp hk hv hd ha lead) (indicatorCode_time (fuel+1) hp hk hv more)
  | succ depth ih =>
    simp only [collapseCode]
    apply wrapCode_time fuel hp hk hv hd hjs ha
    have lead := (leadCode_time hp ha).snd'
    have more := (cons ownEnc).comp (lead.prod hjs)
    have next := fun b : Bool => trimCode_time b hp ha lead
      (ih (fuel+1) more (shiftSlot_time hp.fst'.fst' ha lead (const b)))
    exact rat_mul' (const (1/2)) (rat_add' (next true) (next false))
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.collapseCode_time
