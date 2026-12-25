import CloudExteriorScriptTime
import CloudExteriorExecution
import CloudExteriorSelectEdit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A frame is selected by a finite table on seven availability bits.
Every edge and all lists used by a frame are computed independently
from the original decoded sample and the row. -/
noncomputable section
namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1600000
set_option maxRecDepth 9300

def emit (n : ℕ) (cs : List ℚ) (book : List Pair) (z : Position) (b : Bundle) : ActionRow :=
  (b.1.2.1,b.2.1.2.1,low n cs (oldAt book b),holdsAt book z b,
    deletedAt book z b,addedAt n cs book z b)

def script (n : ℕ) (cs : List ℚ) (book : List Pair) (z : Position) (B : List Bundle) :=
  B.map (emit n cs book z)

abbrev patternEnc := encFinite Pattern
abbrev positionEnc := encFinite Position
abbrev opEnc := encFinite Op
abbrev bundleEnc := encPair lineEnc (encPair editEnc patternEnc)

attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits
  inward entry slot repairs sideRepair choose
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {costs : α → List ℚ}
  {P U : α → Cell} {s : α → ℚ} {A book : α → List Pair} {b : α → Bundle}
  {z : α → Position} {B : α → List Bundle}

theorem low_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat)) (ha : ComputableInPolyTime A src bookEnc) :
    ComputableInPolyTime (fun w => low (n w) (costs w) (A w)) src pairEnc := by
  have j := fst src pairEnc
  have cost := entry_time (hn.comp j) (hc.comp j) (snd src pairEnc)
  refine choose_time (price:=fun w e => -(entry (n w) (costs w) e)) (0,0) ha ?_
  exact (rat_sub' (const 0) cost).of_enc_eq fun _ => by simp

theorem second_time {e : α → Pair} (ha : ComputableInPolyTime A src bookEnc)
    (he : ComputableInPolyTime e src pairEnc) :
    ComputableInPolyTime (fun w => second (A w) (e w)) src pairEnc := by
  have test := bool_not.comp (decide_eq' (snd pairEnc pairEnc) (fst pairEnc pairEnc))
  have l := filterWith test he ha
  have empty := (listIsEmpty' pairEnc).comp l
  have first := (listGetD (encA:=pairEnc) (encL:=bookEnc) (0,0)).comp (l.prod (const 0))
  refine (empty.ite he first).of_enc_eq fun w => ?_
  have same (x y : Pair) : decide (x ≠ y) = !decide (x = y) := by
    by_cases h : x = y <;> simp [h]
  simp only [second,same,Function.comp_apply]
  cases (A w).filter (fun x => !decide (x = e w)) <;> rfl

theorem oldAt_time (hl : ComputableInPolyTime book src bookEnc) (hb : ComputableInPolyTime b src bundleEnc) :
    ComputableInPolyTime (fun w => oldAt (book w) (b w)) src bookEnc :=
  within_time hl hb.fst'.snd'.fst' hb.snd'.fst'.snd'.fst'

attribute [local irreducible] oldAt low second
theorem slotAt_time (hl : ComputableInPolyTime book src bookEnc)
    (hb : ComputableInPolyTime b src bundleEnc) (hz : ComputableInPolyTime z src positionEnc) :
    ComputableInPolyTime (fun w => slotAt (book w) (b w) (z w)) src opEnc := by
  let t := encPair encBool (encPair encBool (encPair patternEnc positionEnc))
  have step : ComputableInPolyTime (fun w : Bool × Bool × Pattern × Position =>
      slot w.1 w.2.1 w.2.2.1 w.2.2.2) t opEnc := finite_time _ .idle
  have one := decide_eq' ((length_list pairEnc).comp (oldAt_time hl hb)) (const 1)
  exact step.comp (one.prod (hb.snd'.fst'.snd'.snd'.fst'.prod (hb.snd'.snd'.prod hz)))

attribute [local irreducible] slotAt
theorem emit_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat)) (hl : ComputableInPolyTime book src bookEnc)
    (hz : ComputableInPolyTime z src positionEnc) (hb : ComputableInPolyTime b src bundleEnc) :
    ComputableInPolyTime (fun w => emit (n w) (costs w) (book w) (z w) (b w)) src actionEnc := by
  have p := hb.fst'.snd'.fst'
  have u := hb.snd'.fst'.snd'.fst'
  have g := hb.snd'.fst'.snd'.snd'.snd'
  have s := hb.fst'.fst'
  have L := oldAt_time hl hb
  have e := low_time hn hc L
  have f := second_time L e
  have op := slotAt_time hl hb hz
  have Y := (listAppend pairEnc).comp ((sideRepair_time hn hc u s hl).prod
    (sideRepair_time hn hc (rest_time p u) (rat_mul' (const (1+Column.rho)) s) hl))
  have idle := decide_eq' op (const Op.idle)
  have hold := decide_eq' op (const Op.hold)
  have keep := decide_eq' op (const Op.keep)
  have other := decide_eq' op (const Op.second)
  have pick := ite_decide keep e (ite_decide other f g)
  have more := (listAppend pairEnc).comp (Y.prod ((cons pairEnc).comp (pick.prod (const []))))
  have added := ite_decide idle (const []) (ite_decide hold Y more)
  refine (p.prod (u.prod (e.prod (hold.prod ((ite_decide idle (const []) L).prod added))))).of_enc_eq fun w => ?_
  simp only [emit,addedAt,deletedAt,holdsAt,Function.comp_apply,repairs]
  cases slotAt (book w) (b w) (z w) <;> rfl

attribute [local irreducible] emit
theorem script_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat)) (hl : ComputableInPolyTime book src bookEnc)
    (hz : ComputableInPolyTime z src positionEnc) (hb : ComputableInPolyTime B src (encList bundleEnc)) :
    ComputableInPolyTime (fun w => script (n w) (costs w) (book w) (z w) (B w)) src scriptEnc := by
  have j := fst src bundleEnc
  exact mapWithInput (f:=fun w => emit (n w) (costs w) (book w) (z w))
    hb (emit_time (hn.comp j) (hc.comp j) (hl.comp j) (hz.comp j) (snd src bundleEnc))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.script_time
