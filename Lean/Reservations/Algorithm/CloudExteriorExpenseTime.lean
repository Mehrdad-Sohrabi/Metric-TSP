import CloudExteriorExpense
import CloudExteriorOccurrenceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Proposals Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1250000
set_option maxRecDepth 8300
attribute [local irreducible] encUnary encNat encRat encIntBin encPair encList encBool
  Event.restrict Event.mass proposalTerm
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {a b : α → Pair} {A : α → Event}
    {xs : α → List ℚ} {l : α → List Pair} {counter : Counter}

theorem entry_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (ha : ComputableInPolyTime a src pairEnc) :
    ComputableInPolyTime (fun x => entry (n x) (xs x) (a x)) src encRat :=
  edge_poly (unary_add' hn (const 1)) hx ha.fst' ha.snd'

attribute [local irreducible] entry
theorem branchCost_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    (h : Event.Runs src A) (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hl : ComputableInPolyTime l src bookEnc)
    (ha : ComputableInPolyTime a src pairEnc) :
    ComputableInPolyTime (fun x => branchCost counter (n x) (xs x) (l x)
      (A x) (a x)) src encRat := by
  have g := h.restrict (test:=fun x e => decide (e = a x)) hn
    (decide_eq' (snd src pairEnc) (ha.comp (fst src pairEnc))) (const 1)
  exact rat_mul' (entry_time hn hx ha) (g.mass time hn hl)

attribute [local irreducible] branchCost
theorem expense_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    (h : Event.Runs src A) (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hl : ComputableInPolyTime l src bookEnc)
    (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc) :
    ComputableInPolyTime (fun x => expense counter (n x) (xs x) (l x)
      (A x) (a x) (b x)) src encRat := by
  have z := fst src pairEnc
  have head := rat_add' (rat_add' (entry_time hn hx ha) (entry_time hn hx hb)) (const (1/2))
  have row := branchCost_time time (h.comp z) (hn.comp z) (hx.comp z) (hl.comp z) (snd src pairEnc)
  have all := mapWithInput (f:=fun x => branchCost counter (n x) (xs x) (l x) (A x))
    (pairs_poly.comp hn) row
  exact rat_add' (rationalSum_poly.comp all) (rat_mul' head (h.mass time hn hl))

theorem proposalBonus_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    {L : α → List Scored} (h : Event.Runs src A)
    (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hl : ComputableInPolyTime l src bookEnc)
    (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc)
    (hL : ComputableInPolyTime L src (encList scoredCode)) :
    ComputableInPolyTime (fun x => proposalBonus counter (n x) (xs x) (l x)
      (A x) (a x) (b x) (L x)) src encRat := by
  have z := fst src scoredCode
  have row := proposalTerm_time time (h.comp z) (hn.comp z) (hx.comp z) (hl.comp z)
    (ha.comp z) (hb.comp z) (snd src scoredCode)
  have all := mapWithInput (f:=fun x => proposalTerm counter (n x) (xs x) (l x)
    (A x) (a x) (b x)) hL row
  exact rat_div' (rationalSum_poly.comp all) (const 3)

theorem roots_time : ComputableInPolyTime roots encUnary bookEnc :=
  mapWith ((snd encUnary encUnary).prod (fst encUnary encUnary)) id' range

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.expense_time
#print axioms Reservations.Exterior.Code.proposalBonus_time
