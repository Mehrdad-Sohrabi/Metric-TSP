import CloudSoftMenu
import CloudSoftHardTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Composing the optimizer with polynomial-time menu data -/
namespace Reservations.Paper.Polygon.Menu
open Turing Turing.MultiTapeTM ComputableInPolyTime Ribbon
set_option maxHeartbeats 2300000
set_option maxRecDepth 10100
attribute [local irreducible] encUnary encRat encBool encList encNat encPair

variable {α β γ : Type} {src : α ↪ List Bool} {item : β ↪ List Bool} {dest : γ ↪ List Bool}

def PairTime {δ : Type} (src : α ↪ List Bool) (item : β ↪ List Bool)
    (result : δ ↪ List Bool) (f : α → β → β → δ) : Prop :=
  ∀ {γ : Type} {dst : γ ↪ List Bool} {p : γ → α} {x y : γ → β},
    ComputableInPolyTime p dst src → ComputableInPolyTime x dst item →
    ComputableInPolyTime y dst item → ComputableInPolyTime (fun z => f (p z) (x z) (y z)) dst result

structure Effective (src : α ↪ List Bool) (item : β ↪ List Bool) (M : α → Menu β) : Prop where
  items : ComputableInPolyTime (fun z => (M z).items) src (encList item)
  slots : ComputableInPolyTime (fun z => (M z).slots) src encUnary
  slot : ∀ {γ : Type} {dst : γ ↪ List Bool} {p : γ → α} {x : γ → β},
    ComputableInPolyTime p dst src → ComputableInPolyTime x dst item →
    ComputableInPolyTime (fun z => (M (p z)).slot (x z)) dst encUnary
  interact : PairTime src item encBool (fun z => (M z).interact)
  hard : PairTime src item encBool (fun z => (M z).hard)
  gain : PairTime src item encRat (fun z => (M z).gain)

variable [DecidableEq β] {M : α → Menu β} (h : Effective src item M)
  {p : γ → α} {x y : γ → β}
include h

theorem Effective.tag_time (hp : ComputableInPolyTime p dest src)
    (hx : ComputableInPolyTime x dest item) :
    ComputableInPolyTime (fun z => (M (p z)).tag (x z)) dest stateCode :=
  (h.slot hp hx).prod (unary_add' (idxOfWithInput (h.items.comp hp) hx) (const 1))

attribute [local irreducible] tag
theorem Effective.states_time :
    ComputableInPolyTime (fun z => (M z).states) src choiceCode := by
  have r := ComputableInPolyTime.range.comp (unary_add' h.slots (const 2))
  have blanks := (ComputableInPolyTime.map ((id' (encIn:=encUnary)).prod
    (const (encOut:=encUnary) 0))).comp r
  have yes := mapWith (h.tag_time (fst src item) (snd src item)) id' h.items
  exact (listAppend stateCode).comp (blanks.prod yes)

theorem Effective.ordered_time :
    PairTime src item keyCode (fun z => (M z).orderedPair) := by
  intro γ dst p x y hp hx hy
  have test := unary_le' (h.slot hp hx) (h.slot hp hy)
  have a := h.tag_time hp hx
  have b := h.tag_time hp hy
  exact test.ite (a.prod b) (b.prod a)

attribute [local irreducible] orderedPair

theorem Effective.bad_time :
    ComputableInPolyTime (fun z => (M z).bad) src (encList keyCode) := by
  have p := fst (encPair src item) item
  have y := snd (encPair src item) item
  have L := filterWith (h.hard p.fst' p.snd' y) id' (h.items.comp (fst src item))
  have row := mapWith (h.ordered_time p.fst' p.snd' y) id' L
  exact flatMapWith row id' h.items

theorem Effective.terms_time :
    ComputableInPolyTime (fun z => (M z).terms) src scoresCode := by
  have p := fst (encPair src item) item
  have y := snd (encPair src item) item
  have L := filterWith (h.interact p.fst' p.snd' y) id' (h.items.comp (fst src item))
  have pair := h.ordered_time p.fst' p.snd' y
  have weighted := pair.fst'.prod (pair.snd'.prod (h.gain p.fst' p.snd' y))
  exact flatMapWith (mapWith weighted id' L) id' h.items

attribute [local irreducible] terms states bad optimize
theorem Effective.winners_time :
    ComputableInPolyTime (fun z => (M z).winners) src (encList item) := by
  have run := optimize_time.comp (h.slots.prod
    (h.states_time.prod (h.terms_time.prod h.bad_time)))
  have p := fst src item
  exact filterWith (contains (run.comp p) (h.tag_time p (snd src item))) id' h.items

end Reservations.Paper.Polygon.Menu
#print axioms Reservations.Paper.Polygon.Menu.Effective.winners_time
