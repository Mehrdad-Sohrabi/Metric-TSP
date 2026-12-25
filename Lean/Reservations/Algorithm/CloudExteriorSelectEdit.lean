import CloudExteriorBoardTime
import CloudExteriorReserveTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1500000
set_option maxRecDepth 8700
def profit (counter : Counter) (nine : Bool) (g : Single) (s : List Bool) (F : List Pair)
    (R : List Line) (r : Line) (a : Edit) :=
  wages nine g.1.1 g.1.2 g.2.1 (decode g.1.1 s) r a +
    (if nine then 0 else reserve counter g s R (F ++ freshEdges a))

def preferred (counter : Counter) (nine : Bool) (g : Single) (s : List Bool) (F : List Pair)
    (R : List Line) (r : Line) :=
  choose (profit counter nine g s F R r)
    (orders nine (g.1.1+1) (decode g.1.1 s) F r) skipEdit

attribute [local irreducible] encRat encNat encUnary encPair encList encBool encBits
  wages orders reserve freshEdges decode
variable {α β : Type} {src : α ↪ List Bool} {enc : β ↪ List Bool}
    {g : α → Single} {s : α → List Bool} {F : α → List Pair}
    {R : α → List Line} {r : α → Line} {a : α → Edit} {counter : Counter}

theorem choose_time {A : α → List β} {price : α → β → ℚ}
    (fallback : β)
    (ha : ComputableInPolyTime A src (encList enc))
    (ht : ComputableInPolyTime (fun w : α × β => price w.1 w.2) (encPair src enc) encRat) :
    ComputableInPolyTime (fun w => choose (price w) (A w) fallback) src enc := by
  let tag := encPair encRat enc
  have cmp : ComputableInPolyTime better (encPair tag tag) encBool :=
    rat_lt' (fst tag tag).fst' (snd tag tag).fst'
  have scored := mapWithInput (f:= fun w z => (price w z,z)) ha (ht.prod (snd src enc))
  exact ((Paper.Cable.Market.best_poly cmp (0,fallback)).comp scored).snd'

theorem profit_time (time : ComputableInPolyTime counter counterEnc encIntBin) (nine : Bool)
    (hg : ComputableInPolyTime g src singleEnc) (hs : ComputableInPolyTime s src encBits)
    (hf : ComputableInPolyTime F src bookEnc) (hR : ComputableInPolyTime R src (encList lineEnc))
    (hr : ComputableInPolyTime r src lineEnc) (ha : ComputableInPolyTime a src editEnc) :
    ComputableInPolyTime (fun w => profit counter nine (g w) (s w) (F w) (R w) (r w) (a w))
      src encRat := by
  have n := hg.fst'.fst'
  have l := decode_time.comp (n.prod hs)
  have curr := wages_time nine n hg.fst'.snd' hg.snd'.fst' l hr ha
  have after := (listAppend pairEnc).comp (hf.prod (freshEdges_time ha))
  exact rat_add' curr (ite' (encC:=encBool) (const nine) (const 0) (reserve_time time hg hs hR after))

attribute [local irreducible] profit
theorem preferred_time (time : ComputableInPolyTime counter counterEnc encIntBin) (nine : Bool)
    (hg : ComputableInPolyTime g src singleEnc) (hs : ComputableInPolyTime s src encBits)
    (hf : ComputableInPolyTime F src bookEnc) (hR : ComputableInPolyTime R src (encList lineEnc))
    (hr : ComputableInPolyTime r src lineEnc) :
    ComputableInPolyTime (fun w => preferred counter nine (g w) (s w) (F w) (R w) (r w))
      src editEnc := by
  have n := hg.fst'.fst'
  have l := decode_time.comp (n.prod hs)
  have menu := orders_time nine (unary_add' n (const 1)) l hf hr
  have j := fst src editEnc
  exact choose_time (price:=fun w => profit counter nine (g w) (s w) (F w) (R w) (r w))
    skipEdit menu (profit_time time nine (hg.comp j) (hs.comp j)
      (hf.comp j) (hR.comp j) (hr.comp j) (snd src editEnc))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.preferred_time
