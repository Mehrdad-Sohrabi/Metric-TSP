import CloudSoftCoverTime
import CloudSoftSelector
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Split location in polynomial time -/
namespace Reservations.Paper.Polygon
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Reservations.Exterior.Code (choose_time)
set_option maxHeartbeats 1150000
set_option maxRecDepth 7700
attribute [local irreducible] encUnary encRat encList encPair encBool encNat

variable {α : Type} {src : α ↪ List Bool} {i j : α → ℕ} {E : α → Scores}
theorem inner_time : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × Arc => inner p.1.1 p.1.2 p.2)
    (encPair stateCode arcCode) encBool := by
  have ends := fst stateCode arcCode
  have e := snd stateCode arcCode
  have a := e.fst'.fst'
  have b := e.snd'.fst'.fst'
  exact bool_and' (bool_and' (decide_eq' a ends.fst') (unary_lt' ends.fst' b))
    (unary_lt' b ends.snd')

theorem pivots_time (he : ComputableInPolyTime E src scoresCode)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun w => pivots (E w) (i w) (j w)) src (encList encUnary) := by
  have L := filterWith inner_time (hi.prod hj) he
  have f := (id' (encIn:=arcCode)).snd'.fst'.fst'
  exact (cons encUnary).comp ((unary_add' hi (const 1)).prod
    ((ComputableInPolyTime.map f).comp L))

attribute [local irreducible] pivots
theorem pivot_time (he : ComputableInPolyTime E src scoresCode)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun w => pivot (E w) (i w) (j w)) src encUnary :=
  choose_time (price:=fun _ (k : ℕ) => (k:ℚ)) 0 (pivots_time he hi hj)
    (rat_natCast.comp (unary_to_binary.comp (snd src encUnary)))

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.pivot_time
