import CloudExteriorSparse
import CloudExteriorExpenseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000
attribute [local irreducible] encBool encNat encList encUnary encRat encPair Event.mass
variable {α β X I : Type} {src : α ↪ List Bool} {dst : β ↪ List Bool}
    {enc : X ↪ List Bool} {tag : I ↪ List Bool}

abbrev limitEnc := encPair encBool encRat

theorem ratMin_time {a b : β → ℚ}
    (ha : ComputableInPolyTime a dst encRat) (hb : ComputableInPolyTime b dst encRat) :
    ComputableInPolyTime (fun z => min (a z) (b z)) dst encRat :=
  (ite_decide (rat_le' ha hb) ha hb).of_enc_eq fun _ => by simp only [min_def]

theorem ratMax_time {a b : β → ℚ}
    (ha : ComputableInPolyTime a dst encRat) (hb : ComputableInPolyTime b dst encRat) :
    ComputableInPolyTime (fun z => max (a z) (b z)) dst encRat :=
  (ite_decide (rat_le' ha hb) hb ha).of_enc_eq fun _ => by simp only [max_def]

theorem clamp_time {a : β → ℚ} {y : β → Ceiling}
    (hy : ComputableInPolyTime y dst limitEnc) (ha : ComputableInPolyTime a dst encRat) :
    ComputableInPolyTime (fun z => clamp (y z) (a z)) dst encRat :=
  hy.fst'.ite (ratMin_time ha hy.snd') ha

variable [DecidableEq X]
theorem later_time {L : β → List X} {u : β → X}
    (hl : ComputableInPolyTime L dst (encList enc)) (hu : ComputableInPolyTime u dst enc) :
    ComputableInPolyTime (fun z => later (L z) (u z)) dst (encList enc) := by
  have p := fst dst enc
  have h := unary_lt' ((idxOfWithInput hl hu).comp p)
    (idxOfWithInput (hl.comp p) (snd dst enc))
  exact filterWith h id' hl

attribute [local irreducible] later clamp

namespace Terms
structure Effective (src : α ↪ List Bool) (enc : X ↪ List Bool) (tag : I ↪ List Bool)
    (A : α → Terms X I) : Prop where
  states : ∀ {β : Type} {dst : β ↪ List Bool} {p : β → α} {u : β → X},
    ComputableInPolyTime p dst src → ComputableInPolyTime u dst enc →
    ComputableInPolyTime (fun z => (A (p z)).states (u z)) dst (encList tag)
  rate : ∀ {β : Type} {dst : β ↪ List Bool} {p : β → α} {u : β → X},
    ComputableInPolyTime p dst src → ComputableInPolyTime u dst enc → ∀ b,
    ComputableInPolyTime (fun z => (A (p z)).rate (u z) b) dst encRat
  price : ∀ {β : Type} {dst : β ↪ List Bool} {p : β → α} {u : β → X} {i : β → I},
    ComputableInPolyTime p dst src → ComputableInPolyTime u dst enc →
    ComputableInPolyTime i dst tag → ∀ b,
    ComputableInPolyTime (fun z => (A (p z)).price (u z) (i z) b) dst encRat
  refine : ∀ {β : Type} {dst : β ↪ List Bool} {p : β → α} {u : β → X} {i : β → I} {E : β → Event},
    ComputableInPolyTime p dst src → ComputableInPolyTime u dst enc →
    ComputableInPolyTime i dst tag → Event.Runs dst E →
    Event.Runs dst (fun z => (A (p z)).refine (E z) (u z) (i z))

def Efficient (src : α ↪ List Bool) (enc : X ↪ List Bool)
    (f : α → ℕ → List Pair → Continuation X) : Prop :=
  ∀ {β : Type} {dst : β ↪ List Bool} {p : β → α} {n : β → ℕ} {l : β → List Pair}
    {K : β → List X} {E : β → Event} {y : β → Ceiling},
    ComputableInPolyTime p dst src → ComputableInPolyTime n dst encUnary →
    ComputableInPolyTime l dst bookEnc → ComputableInPolyTime K dst (encList enc) →
    Event.Runs dst E → ComputableInPolyTime y dst limitEnc →
    ComputableInPolyTime (fun z => f (p z) (n z) (l z) (K z) (E z) (y z)) dst encRat

variable {counter : Counter} {A : α → Terms X I} {f : α → ℕ → List Pair → Continuation X}
    {p : β → α} {u : β → X} {i : β → I} {n : β → ℕ} {l : β → List Pair}
    {K : β → List X} {E : β → Event} {y : β → Ceiling}
    (time : ComputableInPolyTime counter counterEnc encIntBin)
    (h : Effective src enc tag A)
    (ih : Efficient src enc f)

include time h ih in
theorem Effective.rectangle_time
    (hp : ComputableInPolyTime p dst src) (hn : ComputableInPolyTime n dst encUnary)
    (hl : ComputableInPolyTime l dst bookEnc) (hk : ComputableInPolyTime K dst (encList enc))
    (he : Event.Runs dst E) (hy : ComputableInPolyTime y dst limitEnc)
    (hu : ComputableInPolyTime u dst enc) (hi : ComputableInPolyTime i dst tag) (b : Bool) :
    ComputableInPolyTime (fun z =>
      (A (p z)).rectangle counter (n z) (l z) (f (p z) (n z) (l z)) (K z) (E z)
        (y z) (u z) (i z) b) dst encRat := by
  have ht := clamp_time hy (h.price hp hu hi b)
  have hf := h.refine hp hu hi he
  have pay := rat_mul' (ratMax_time (const 0) ht) (hf.mass time hn hl)
  have next := ih hp hn hl hk hf ((const true).prod ht)
  exact rat_mul' (h.rate hp hu b) (rat_sub' pay next)

attribute [local irreducible] rectangle
include time h ih in
theorem Effective.step_time
    (hp : ComputableInPolyTime p dst src) (hn : ComputableInPolyTime n dst encUnary)
    (hl : ComputableInPolyTime l dst bookEnc) (hk : ComputableInPolyTime K dst (encList enc))
    (he : Event.Runs dst E) (hy : ComputableInPolyTime y dst limitEnc)
    (hu : ComputableInPolyTime u dst enc) :
    ComputableInPolyTime (fun z =>
      (A (p z)).step counter (n z) (l z) (f (p z) (n z) (l z)) (K z) (E z)
        (y z) (u z)) dst encRat := by
  have j := fst dst tag
  have rest := later_time hk hu
  have r := h.rectangle_time time ih (hp.comp j) (hn.comp j) (hl.comp j)
    (rest.comp j) (he.comp j) (hy.comp j) (hu.comp j) (snd dst tag)
  exact rationalSum_poly.comp (mapWithInput (f:=fun z i =>
    let s := (A (p z)).rectangle counter (n z) (l z) (f (p z) (n z) (l z))
      (later (K z) (u z)) (E z) (y z) (u z) i
    s true + s false) (h.states hp hu) (rat_add' (r true) (r false)))

attribute [local irreducible] step
include time h in
theorem Effective.run_time (k : ℕ) :
    Efficient src enc (fun p n l => (A p).run counter n l k) := by
  induction k with
  | zero =>
    intro β dst p n l K E y _ _ _ _ _ _
    simp only [run]
    exact const 0
  | succ k prev =>
    intro β dst p n l K E y hp hn hl hk he hy
    have j := fst dst enc
    have row := h.step_time time (f:=fun p n l => (A p).run counter n l k) (@prev) (hp.comp j) (hn.comp j) (hl.comp j)
      (hk.comp j) (he.comp j) (hy.comp j) (snd dst enc)
    simp only [run]
    exact rationalSum_poly.comp (mapWithInput (f:=fun z =>
      (A (p z)).step counter (n z) (l z) ((A (p z)).run counter (n z) (l z) k)
        (K z) (E z) (y z)) hk row)

end Terms
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Terms.Effective.run_time
