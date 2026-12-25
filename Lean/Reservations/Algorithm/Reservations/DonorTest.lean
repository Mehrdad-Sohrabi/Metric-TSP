import Reservations.ExceptionalLinks

/-!
# Only the two stated panels can require a reimbursement

The test for a parent of type two or three is vacuous. Outside 33 and
55 the type-one parent has no reduction and a double child cannot claim
a saving. This leaves only the two payment inequalities of the source
calculation.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1250000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j i k : J} {p : D.Profile j} {x : Mask A} {s : J → Bool} {b c : Bool}
  (Z : D.Family) (v : Statements Z)

theorem surplus_nonneg (reg : D.Regular) (hh : D.Distinct)
    (i : J) (b : Bool) (x : Mask A) (s : J → Bool) : 0 ≤ surplus Z v i b x s :=
  sub_nonneg.mpr (settled_floor Z v reg hh 0 i b x s)

theorem shift_floor (act : x (D.mark j) = 0) :
    spread Z v j b x s = (v j).cost b x s := by
  rw [spread,firm,active_settled _ _ _ _ _ _ act]
  simp [rawPayment,act]

theorem spread_nonexception (reg : D.Regular) (hh : D.Distinct)
    (small : number (Z i).code < 300)
    (na : ((Z i).item x s).key ≠ 55) (nb : ((Z i).item x s).key ≠ 33)
    (b : Bool) : 0 ≤ spread Z v i b x s := by
  by_cases ha : x (D.mark i) = 0
  swap
  · rw [spread,firm,inactive_settled _ _ _ _ _ _ ha]
    exact sub_nonneg.mpr (payment_ge _ _ _ _ _ _)
  rw [shift_floor Z v ha]
  cases v i with
  | plain _ _ => exact le_rfl
  | child a => have h := a.layout; omega
  | zero a =>
    let C := decide (x (D.value i b) = 0)
    have hr := (a.range x s).1.trans (a.pointwise reg hh b C x s).1
    by_cases he : s i = b <;>
      simp [Settlement.cost,Settlement.inc,ZeroSources.shift,he] <;> exact hr
  | single a =>
    let C := decide (x (D.value i b) = 0)
    have hr := (a.need_range C x s).1.trans (a.raise_limits reg hh b C x s).1
    have hC (u) : a.rebateC b u x s = 0 := by
      have hx := a.rangeC x s
      have hy := a.rebateC_limits b u x s
      simp [Profile.event,ind,na] at hx
      linarith only [hx,hy]
    have hB (u) : a.rebateB b u x s = 0 := by
      have hx := a.rangeB x s
      have hy := a.rebateB_limits b u x s
      simp [Profile.event,ind,nb] at hx
      linarith only [hx,hy]
    by_cases he : s i = b <;>
      simp [Settlement.cost,Settlement.inc,SingleSources.inc,he,hC,hB,Profile.event,ind,na] <;>
      exact hr

theorem pay_nonexception (reg : D.Regular) (hh : D.Distinct)
    (act : x (D.mark j) = 0) (hd : D.Double j)
    (off : ¬ Ckey ((Z j).item x s).key) : 0 ≤ (v j).payment x s := by
  have h := (v j).relief reg hh x s act
  have high := ((Z j).number_double).mpr hd
  have he : (v j).claim x s = 0 := by
    cases v j with
    | zero a => rfl
    | single a => have e := a.layout; omega
    | plain _ _ => rfl
    | child a =>
      simp [Ckey] at off
      have h := a.savingRange x s
      simp [Profile.jointC,Profile.event,ind,off.1,off.2] at h
      unfold Settlement.claim
      linarith only [h]
  simpa [he] using h

theorem Doubled.big_parent (P : D.Doubled j) (hz : Z j = Profile.double P)
    (hd : D.Double P.i) (reg : D.Regular) (hh : D.Distinct) (act : x (D.mark j) = 0) :
    0 ≤ (v j).payment x s := by
  have he : number (Z j).code/10%10 = 3 := by
    rw [hz,P.index]
    simp [kind,hd]
  have lo := ((Z j).number_double).mpr P.double
  cases v j with
  | zero a => have h := a.layout; omega
  | single a => have h := a.layout; omega
  | child a => have h := a.layout; omega
  | plain _ _ => simp [Settlement.payment,Settlement.cost,Settlement.inc]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.spread_nonexception
