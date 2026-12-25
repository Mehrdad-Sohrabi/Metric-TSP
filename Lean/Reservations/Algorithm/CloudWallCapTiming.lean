import CloudWallCapArithmetic
import CloudFlexRiseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for the admissibility test and site payment -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex.Measure
set_option maxHeartbeats 2200000
set_option maxRecDepth 9400

abbrev fourCode := encPair encRat (encPair encRat (encPair encRat encRat))
abbrev flagsCode := encPair encBool (encPair encBool (encPair encBool encBool))
abbrev amountCode := encPair encRat (encPair encRat encRat)
abbrev valuesCode := encPair fourCode fourCode
abbrev recordCode := encPair (encPair flagsCode amountCode) (encPair valuesCode encRat)

section
attribute [local irreducible] encUnary encRat encList encNat encPair

theorem path_poly : ComputableInPolyTime path fourCode encRat := by
  have p := id' (encIn:=fourCode)
  have a := minPoly (const 1) (rat_div' p.snd'.snd'.snd' (const Column.h))
  have b := maxPoly (const 0) (rat_sub' (rat_sub' (const 1) p.fst') (const Column.theta))
  have t := minPoly (const 1) (rat_div' b (const Column.h))
  exact rat_mul' (const (Column.B / Column.v)) (rat_sub' a t)

theorem fund_poly : ComputableInPolyTime fund fourCode encRat := by
  have p := id' (encIn:=fourCode)
  have a := rat_sub' (rat_mul' (const Column.d) p.fst')
    (rat_mul' (const Column.share) p.snd'.fst')
  exact rat_sub' a (rat_mul' (const (1.26 * Column.gamma)) p.snd'.snd'.fst')

attribute [local irreducible] path fund

theorem residual_poly : ComputableInPolyTime
    (fun p : (Four × Four) × ℚ => residual p.1.1 p.1.2 p.2)
    (encPair valuesCode encRat) encRat := by
  have p := fst valuesCode encRat
  have s := snd valuesCode encRat
  have t := rat_sub' (rat_sub' (const 0.062563) (fund_poly.comp p.snd'))
    (rat_mul' (const 1.21) p.fst'.snd'.fst')
  have u := rat_sub' (rat_sub' t (rat_mul' (const 2.6) p.snd'.snd'.snd'.snd'))
    (rat_mul' (const 35.569) (rat_sub' p.fst'.fst' (const Column.f)))
  exact rat_sub' (rat_sub' u s) (path_poly.comp p.fst')

theorem close_poly : ComputableInPolyTime (fun p : ℚ × ℚ => close p.1 p.2)
    (encPair encRat encRat) encBool := by
  have t := fst encRat encRat
  have z := snd encRat encRat
  exact bool_and' (rat_lt' t (const 0.063))
    (bool_or' (rat_le' t (const 0.05)) (rat_lt' z (const 0.10)))

theorem nonzero_poly : ComputableInPolyTime (fun q : ℚ => decide (q ≠ 0))
    encRat encBool := by
  have t := id' (encIn:=encRat)
  exact (bool_or' (rat_lt' t (const 0)) (rat_lt' (const 0) t)).of_enc_eq
    (fun x => by
      apply congrArg encBool
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq,lt_or_lt_iff_ne])

attribute [local irreducible] close residual

theorem possible_poly :
    ComputableInPolyTime (fun p : Flags × Four × Four => possible p.1 p.2.1 p.2.2)
      (encPair flagsCode valuesCode) encBool := by
  have m := fst flagsCode valuesCode
  have a := (snd flagsCode valuesCode).fst'
  have b := (snd flagsCode valuesCode).snd'
  have t := bool_and' (bool_and' (rat_lt' a.fst' (const Column.k0)) m.fst')
    (bool_and' m.snd'.fst' m.snd'.snd'.fst')
  have z := a.snd'.snd'.fst'
  have u := bool_and' (bool_and' t (rat_lt' a.fst' (const Sites.z₁))) (rat_le' z (const Column.y))
  have v := bool_and' (bool_and' u (rat_lt' b.fst' (const 0.145)))
    (bool_or' (nonzero_poly.comp b.snd'.fst') (rat_lt' b.fst' (const 0.064)))
  have o := rat_add' a.snd'.fst' b.snd'.snd'.fst'
  have w := bool_and' (bool_and' v (close_poly.comp (o.prod z))) (rat_lt' z (const 0.23))
  exact bool_and' w (close_poly.comp ((rat_add' o b.snd'.snd'.snd').prod z))

attribute [local irreducible] possible

theorem pending_poly : ComputableInPolyTime pending recordCode encBool := by
  have p := id' (encIn:=recordCode)
  have m := p.fst'.fst'
  have u := p.fst'.snd'
  have t := bool_and' (possible_poly.comp (m.prod p.snd'.fst')) m.snd'.snd'.snd'
  exact bool_and' (bool_and' t (rat_le' (const 0.05) u.snd'.fst'))
    (rat_lt' u.snd'.snd' (rat_mul' u.fst' (const 0.00319)))

attribute [local irreducible] pending

theorem price_poly : ComputableInPolyTime price recordCode encRat := by
  have p := id' (encIn:=recordCode)
  have a := rat_mul' p.fst'.snd'.fst' (residual_poly.comp p.snd')
  have b := rat_mul' (const 19.66) p.fst'.snd'.snd'.snd'
  exact ComputableInPolyTime.ite pending_poly (maxPoly (const 0) (rat_sub' a b)) (const 0)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.price_poly
