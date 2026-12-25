import CloudSoftSolve
import CloudSoftArcTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Each table entry is computed in polynomial time -/
namespace Reservations.Paper.Polygon
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Reservations.Exterior.Code (choose_time)
open Reservations.Paper.Flex (rationalSum_poly)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8400

attribute [local irreducible] encUnary encRat encList encPair encBool encNat pivot

variable {α : Type} {src : α ↪ List Bool}
  {E : α → Scores} {A : α → Choice} {T : α → Table} {k : α → Key} {c : α → State}

theorem read_time (ht : ComputableInPolyTime T src tableCode)
    (hk : ComputableInPolyTime k src keyCode) :
    ComputableInPolyTime (fun w => read (T w) (k w)) src choiceCode := by
  have test := decide_eq' (snd keyCode rowCode).fst' (fst keyCode rowCode)
  have rows := filterWith test hk ht
  have data := (ComputableInPolyTime.map (snd keyCode choiceCode)).comp rows
  exact (listGetD (encA:=choiceCode) (encL:=encList choiceCode) []).comp (data.prod (const 0))

theorem value_time (he : ComputableInPolyTime E src scoresCode)
    (ha : ComputableInPolyTime A src choiceCode) :
    ComputableInPolyTime (fun w => value (E w) (A w)) src encRat := by
  have W := fst choiceCode arcCode
  have e := snd choiceCode arcCode
  have ok := bool_and' (contains W e.fst') (contains W e.snd'.fst')
  exact rationalSum_poly.comp (mapWith (ok.ite e.snd'.snd' (const 0)) ha he)

attribute [local irreducible] read value
theorem combine_time (ht : ComputableInPolyTime T src tableCode)
    (hk : ComputableInPolyTime k src keyCode) (hc : ComputableInPolyTime c src stateCode) :
    ComputableInPolyTime (fun w => combine (T w) (k w) (c w)) src choiceCode :=
  (listAppend stateCode).comp ((read_time ht (hk.fst'.prod hc)).prod
    (read_time ht (hc.prod hk.snd')))

attribute [local irreducible] combine
theorem options_time (ha : ComputableInPolyTime A src choiceCode)
    (he : ComputableInPolyTime E src scoresCode) (ht : ComputableInPolyTime T src tableCode)
    (hk : ComputableInPolyTime k src keyCode) :
    ComputableInPolyTime (fun w => options (A w) (E w) (T w) (k w)) src (encList choiceCode) := by
  have split := pivot_time he hk.fst'.fst' hk.snd'.fst'
  have test := decide_eq' (snd encUnary stateCode).fst' (fst encUnary stateCode)
  have candidates := filterWith test split ha
  have j := fst src stateCode
  exact mapWith (combine_time (ht.comp j) (hk.comp j) (snd src stateCode)) id' candidates

attribute [local irreducible] options
theorem move_time (ha : ComputableInPolyTime A src choiceCode)
    (he : ComputableInPolyTime E src scoresCode) (ht : ComputableInPolyTime T src tableCode)
    (hk : ComputableInPolyTime k src keyCode) :
    ComputableInPolyTime (fun w => move (A w) (E w) (T w) (k w)) src choiceCode := by
  have f := value_time (he.comp (fst src choiceCode)) (snd src choiceCode)
  have win := choose_time (price:=fun w => value (E w)) [] (options_time ha he ht hk) f
  have pair := (cons stateCode).comp (hk.fst'.prod
    ((cons stateCode).comp (hk.snd'.prod (const []))))
  exact (unary_lt' (unary_add' hk.fst'.fst' (const 1)) hk.snd'.fst').ite win pair

attribute [local irreducible] move
theorem update_time (ha : ComputableInPolyTime A src choiceCode)
    (he : ComputableInPolyTime E src scoresCode) (ht : ComputableInPolyTime T src tableCode)
    (hk : ComputableInPolyTime k src keyCode) :
    ComputableInPolyTime (fun w => update (A w) (E w) (T w) (k w)) src choiceCode :=
  filterWith (contains (fst choiceCode stateCode) (snd choiceCode stateCode))
    (move_time ha he ht hk) ha

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.update_time
