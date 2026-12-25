import CloudExteriorOccurrence
import CloudExteriorCutTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Proposals Paper.Flex
set_option maxHeartbeats 1250000
set_option maxRecDepth 8300
attribute [local irreducible] encUnary encNat encRat encIntBin encPair encList encBool
  Event.imposeCount Event.mass prizes
variable {α : Type} {src : α ↪ List Bool} {P I U V : α → Cell} {n : α → ℕ}
    {a b : α → Pair} {A : α → Event}

theorem Event.Runs.occurrence (h : Runs src A)
    (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc)
    (hp : ComputableInPolyTime P src nodeCode)
    (hi : ComputableInPolyTime I src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode)
    (hv : ComputableInPolyTime V src nodeCode) :
    Runs src (fun x => (A x).occurrence (n x) (a x) (b x) (P x) (I x) (U x) (V x)) := by
  have m := unary_add' hn (const 1)
  have j := fst src pairEnc
  have e := snd src pairEnc
  have g := h.imposeCount (test:=fun x => inside (P x)) hn ha hb
    (inside_time (hp.comp j) e) (unary_sub' (size_time m hp) (const 1))
  have f := g.imposeCount (test:=fun x => inside (I x)) hn ha hb
    (inside_time (hi.comp j) e) (unary_sub' (size_time m hi) (const 1))
  have k := f.imposeCount (test:=fun x => bridge (V x) (I x)) hn ha hb
    (bridge_time (hv.comp j) (hi.comp j) e) (const 1)
  have r := k.imposeCount (test:=fun x => inward (P x) (U x)) hn ha hb
    (inward_time (hp.comp j) (hu.comp j) e) (const 1)
  exact r.imposeCount (test:=fun x => outward (P x) (U x)) hn ha hb
    (outward_time (hp.comp j) (hu.comp j) e) (const 1)

attribute [local irreducible] Event.occurrence
theorem proposalTerm_time {counter : Counter} (time : ComputableInPolyTime counter counterEnc encIntBin)
    {xs : α → List ℚ} {l : α → List Pair} {z : α → Scored} (h : Event.Runs src A)
    (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hl : ComputableInPolyTime l src bookEnc)
    (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc)
    (hz : ComputableInPolyTime z src scoredCode) :
    ComputableInPolyTime (fun x => proposalTerm counter (n x) (xs x) (l x)
      (A x) (a x) (b x) (z x)) src encRat := by
  have r := prizes_poly.comp (((unary_add' hn (const 1)).prod hx).prod hz)
  have p := hz.snd'.fst'
  have i := hz.snd'.snd'.fst'
  have u := hz.snd'.snd'.snd'.snd'.fst'
  have v := hz.snd'.snd'.snd'.snd'.snd'
  have left := (h.occurrence hn ha hb p i u v).mass time hn hl
  have right := (h.occurrence hn ha hb p i v u).mass time hn hl
  exact rat_add' (rat_mul' r.fst' left) (rat_mul' r.snd' right)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.proposalTerm_time
