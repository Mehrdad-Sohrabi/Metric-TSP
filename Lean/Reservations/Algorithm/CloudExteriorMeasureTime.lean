import CloudExteriorMeasure
import CloudExteriorExpenseTime
import CloudExteriorPrefixTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Proposals Paper.Flex
set_option maxHeartbeats 1650000
set_option maxRecDepth 8700
attribute [local irreducible] encUnary encNat encRat encIntBin encPair encList encBool encBits
  Event.mass expense proposalBonus roots entry prefixEvent
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {a b : α → Pair} {A : α → Event}
    {xs costs : α → List ℚ} {l : α → List Pair} {s : α → List Bool} {counter : Counter}

abbrev rootEnc (src : α ↪ List Bool) := encPair (encPair src pairEnc) pairEnc
abbrev ticketEnc := encPair inputEnc (encPair (encList encRat) (encList scoredCode))
abbrev momentEnc := encPair (encPair ticketEnc bookEnc) encBits

theorem rootSum_time {f : α → Reward} (hn : ComputableInPolyTime n src encUnary)
    (hf : ComputableInPolyTime (fun p : (α × Pair) × Pair => f p.1.1 p.1.2 p.2)
      (rootEnc src) encRat) :
    ComputableInPolyTime (fun x => rootSum (n x) (f x)) src encRat := by
  have r := roots_time.comp hn
  have col := mapWithInput (f:=fun p : α × Pair => f p.1 p.2)
    (r.comp (fst src pairEnc)) hf
  exact rationalSum_poly.comp (mapWithInput
    (f:=fun x a => ((roots (n x)).map (f x a)).sum) r (rationalSum_poly.comp col))

theorem factorRoot_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (ha : ComputableInPolyTime a src pairEnc) (hb : ComputableInPolyTime b src pairEnc) :
    ComputableInPolyTime (fun x => factorRoot (n x) (xs x) (a x) (b x)) src encRat :=
  rat_mul' (rat_div' (entry_time hn hx ha) (const 2)) (rat_div' (entry_time hn hx hb) (const 2))

attribute [local irreducible] factorRoot rootSum
theorem evaluatePrefix_time (time : ComputableInPolyTime counter counterEnc encIntBin)
    {reward : α → Reward}
    (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hl : ComputableInPolyTime l src bookEnc)
    (hs : ComputableInPolyTime s src encBits)
    (hr : ComputableInPolyTime (fun p : (α × Pair) × Pair => reward p.1.1 p.1.2 p.2)
      (rootEnc src) encRat) :
    ComputableInPolyTime (fun x => evaluatePrefix counter (n x) (xs x) (costs x) (l x)
      (s x) (reward x)) src (encPair encRat encRat) := by
  have input := fst (encPair src pairEnc) pairEnc
  have j := input.fst'
  have m := hn.comp j
  have a := input.snd'
  have b := snd (encPair src pairEnc) pairEnc
  have r := factorRoot_time m (hx.comp j) a b
  have e := prefix_time m a b (hs.comp j)
  have mass := e.mass time m (hl.comp j)
  have costs' := expense_time time e m (hc.comp j) (hl.comp j) a b
  exact (rootSum_time (f:=fun x a b => factorRoot (n x) (xs x) a b *
    (prefixEvent (n x) a b (s x)).mass counter (n x) (l x)) hn (rat_mul' r mass)).prod
    (rootSum_time (f:=fun x a b => factorRoot (n x) (xs x) a b *
      (expense counter (n x) (costs x) (l x) (prefixEvent (n x) a b (s x)) a b -
        reward x a b)) hn (rat_mul' r (rat_sub' costs' hr)))

attribute [local irreducible] evaluatePrefix
theorem proposalMoment_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (proposalMoment counter) momentEnc (encPair encRat encRat) := by
  have input := fst (encPair ticketEnc bookEnc) encBits
  have n := input.fst'.fst'.fst'
  have xs := input.fst'.fst'.snd'
  have costs := input.fst'.snd'.fst'
  have L := input.fst'.snd'.snd'
  have l := input.snd'
  have s := snd (encPair ticketEnc bookEnc) encBits
  have z := fst (encPair momentEnc pairEnc) pairEnc
  have j := z.fst'
  have a := z.snd'
  have b := snd (encPair momentEnc pairEnc) pairEnc
  have e := prefix_time (n.comp j) a b (s.comp j)
  have r := proposalBonus_time time e (n.comp j) (xs.comp j) (l.comp j) a b (L.comp j)
  exact evaluatePrefix_time time (reward:=fun p a b =>
    proposalBonus counter p.1.1.1.1 p.1.1.1.2 p.1.2
      (prefixEvent p.1.1.1.1 a b p.2) a b p.1.1.2.2) n xs costs l s r

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.proposalMoment_time
