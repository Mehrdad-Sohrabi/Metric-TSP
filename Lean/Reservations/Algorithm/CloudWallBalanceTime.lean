import CloudWallCapTiming
import CloudWallCapBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Arithmetic time bounds for normalized pair prices and surplus bills -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex.Measure
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500
abbrev pricesCode := encPair encRat encRat
abbrev billCode := encPair pricesCode (encPair encRat encBool)
abbrev amountsCode := encPair fourCode amountCode

section
attribute [local irreducible] encPair encRat encList encNat encUnary

theorem surcharge_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ => surcharge p.1 p.2) pricesCode encRat := by
  have z := rat_div' (snd encRat encRat) (fst encRat encRat)
  have b := maxPoly (const 0) (rat_sub' (rat_sub' z (const 1)) (const Column.u))
  exact rat_div' b (const (1 + Column.u))

theorem adjusted_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ => adjusted p.1 p.2) pricesCode encRat :=
  maxPoly (snd encRat encRat) (rat_mul' (const (1 + Column.u)) (fst encRat encRat))

attribute [local irreducible] surcharge adjusted

theorem extra_poly : ComputableInPolyTime extra fourCode encRat := by
  have p := id' (encIn:=fourCode)
  have a := adjusted_poly.comp (p.fst'.prod p.snd'.fst')
  have b := adjusted_poly.comp (p.fst'.prod p.snd'.snd'.fst')
  have v := adjusted_poly.comp (p.fst'.prod p.snd'.snd'.snd')
  exact maxPoly (const 0) (rat_sub' (minPoly a b) v)

theorem bill_poly :
    ComputableInPolyTime (fun p : (ℚ × ℚ) × ℚ × Bool => bill p.1.1 p.1.2 p.2.1 p.2.2)
      billCode encRat := by
  have x := fst pricesCode (encPair encRat encBool)
  have y := snd pricesCode (encPair encRat encBool)
  have u := rat_mul' (const (1 - Column.u / Column.rho)) (rat_mul' (const Column.mu) x.fst')
  have d := rat_mul' (const Column.u) (rat_div' x.fst' (const (1 - 1 / Column.mu)))
  have a := rat_sub' u (rat_sub' (adjusted_poly.comp x) d)
  have b := ComputableInPolyTime.ite y.snd' (const (encOut:=encRat) (1:ℚ)) (const 0)
  exact rat_mul' a (rat_sub' b y.fst')

attribute [local irreducible] extra

theorem debit_poly :
    ComputableInPolyTime (fun p : Four × Amount => debit p.1 p.2.1 p.2.2.1)
      amountsCode encRat := by
  have p := fst fourCode amountCode
  have t := snd fourCode amountCode
  have a := rat_add' (rat_add' (const 1) (rat_mul' (const 2) t.fst'))
    (rat_div' t.snd'.fst' (const 2))
  have left := rat_add' (rat_mul' (rat_mul' (const Column.ds) p.fst') a) (extra_poly.comp p)
  have gap := rat_sub' (const (Column.ds / (1 + Column.u)))
    (surcharge_poly.comp (p.fst'.prod p.snd'.fst'))
  have right := rat_mul' (rat_mul' (const (1 + Column.u)) p.fst') t.fst'
  exact rat_sub' left (rat_mul' right gap)

attribute [local irreducible] debit

theorem amounts_poly :
    ComputableInPolyTime (fun p : Four × Amount => amounts p.1 p.2)
      amountsCode amountCode := by
  have p := fst fourCode amountCode
  have t := snd fourCode amountCode
  have a := rat_mul' (rat_mul' (const Column.ds) p.fst') (rat_div' t.snd'.fst' (const 2))
  have b := rat_add' (rat_add' t.snd'.snd' a) debit_poly
  exact p.fst'.prod ((surcharge_poly.comp (p.fst'.prod p.snd'.fst')).prod b)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.amounts_poly
#print axioms Reservations.Paper.Due.bill_poly
