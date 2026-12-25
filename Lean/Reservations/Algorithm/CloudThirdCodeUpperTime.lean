import CloudThirdCodeUpper
import CloudThirdCodeBiasTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Uniform polynomial-time bounds for each fixed truncation depth -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading
  slotWord firstCode settled markWord xorBits leadCode biasCode eval
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {i : α → Owner}
    {n k : α → ℕ} {v a : α → Bits} {c : α → ℚ} {b : α → Bool}

theorem shiftSlot_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src nodeCode) (hi : ComputableInPolyTime i src ownEnc)
    (hb : ComputableInPolyTime b src encBool) :
    ComputableInPolyTime (fun x => shiftSlot (n x) (a x) (i x) (b x)) src nodeCode :=
  xorBits_poly.comp ((hn.prod ha).prod (slotWord_time hi hb))

theorem phaseCode_time (hn : ComputableInPolyTime n src encUnary)
    (hv : ComputableInPolyTime v src nodeCode) (ha : ComputableInPolyTime a src nodeCode)
    (hc : ComputableInPolyTime c src encRat) :
    ComputableInPolyTime (fun x => phaseCode (n x) (v x) (a x) (c x)) src encRat :=
  ComputableInPolyTime.ite (eval_poly.comp ((hn.prod hv).prod ha))
    (rat_sub' (const 0) hc) hc

attribute [local irreducible] phaseCode shiftSlot

theorem upperCode_time (depth : ℕ)
    (hp : ComputableInPolyTime p src bookEnc) (hk : ComputableInPolyTime k src encNat)
    (hv : ComputableInPolyTime v src nodeCode) (ha : ComputableInPolyTime a src nodeCode)
    (hc : ComputableInPolyTime c src encRat) :
    ComputableInPolyTime (fun x => upperCode depth (p x) (k x) (v x) (a x) (c x)) src encRat := by
  induction depth generalizing a c with
  | zero =>
    simp only [upperCode]
    exact ComputableInPolyTime.ite (settled_time hk ha) (phaseCode_time hp.fst'.fst' hv ha hc)
      (ComputableInPolyTime.ite (rat_lt' hc (const 0)) (rat_sub' (const 0) hc) hc)
  | succ d ih =>
    have n := hp.fst'.fst'
    have m := leadCode_time hp ha
    have neg := rat_sub' (const 0) hc
    have l := ih (shiftSlot_time n ha m.snd' (const true)) neg
    have r := ih (shiftSlot_time n ha m.snd' (const false)) neg
    have q := rat_div' (biasCode_time hp m.snd') (const 2)
    simp only [upperCode]
    exact ComputableInPolyTime.ite (settled_time hk ha) (phaseCode_time n hv ha hc)
      (ComputableInPolyTime.ite m.fst' (rat_mul' q (rat_add' l r)) (const 0))
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.upperCode_time
