import CloudSoftHard
import CloudSoftTableTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time with hard conflicts and signed rational scores -/
namespace Reservations.Paper.Polygon
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Reservations.Exterior.Code (ratMax_time)
open Reservations.Paper.Flex (rationalSum_poly)
set_option maxHeartbeats 1350000
set_option maxRecDepth 8200
attribute [local irreducible] encUnary encRat encList encPair encBool encNat solve

abbrev instanceCode := encPair encUnary (encPair choiceCode (encPair scoresCode (encList keyCode)))

theorem fine_time : ComputableInPolyTime fine scoresCode encRat := by
  have p := (id' (encIn:=arcCode)).snd'.snd'
  have abs : ComputableInPolyTime (fun e : Arc => |e.2.2|) arcCode encRat :=
    (ratMax_time p (rat_sub' (const 0) p)).of_enc_eq fun _ => by simp [abs_eq_max_neg]
  have s := rationalSum_poly.comp (ComputableInPolyTime.map abs)
  exact rat_add' (rat_mul' (const 2) s) (const 1)

theorem adjusted_time : ComputableInPolyTime
    (fun p : Scores × List Key => adjusted p.1 p.2)
    (encPair scoresCode (encList keyCode)) scoresCode := by
  have k := snd encRat keyCode
  have arc := k.fst'.prod (k.snd'.prod (rat_sub' (const 0) (fst encRat keyCode)))
  have E := fst scoresCode (encList keyCode)
  have F := snd scoresCode (encList keyCode)
  exact (listAppend arcCode).comp (E.prod (mapWith arc (fine_time.comp E) F))

theorem optimize_time : ComputableInPolyTime optimize instanceCode choiceCode := by
  have p := id' (encIn:=instanceCode)
  exact solve_time.comp (p.fst'.prod (p.snd'.fst'.prod (adjusted_time.comp p.snd'.snd')))

theorem optimum_time :
    ComputableInPolyTime (fun p : Instance => value p.2.2.1 (optimize p)) instanceCode encRat :=
  value_time (id' (encIn:=instanceCode)).snd'.snd'.fst' optimize_time

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.optimize_time
#print axioms Reservations.Paper.Polygon.optimum_time
