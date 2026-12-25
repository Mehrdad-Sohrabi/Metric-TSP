import Reservations.CertInteger
import Reservations.CertLift

/-!
# Linking the integer control entries to the exact class sums

The 45 cases below index the unrolled control code by the numbers of
ones in the three groups of binary arguments. Every control uses the
same input data. The class denominator is 4·100⁵ times the class size.
The equality with the frozen `ctrls` code is checked by definitional
equality in `CertControlBox`.
-/

namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 7000000
set_option maxRecDepth 14000

namespace IntBox
variable (B : IntBox)

structure Terms where
  pos : ℕ
  neg : ℕ
  correction : M
  divisor : ℕ

/-- Positive terms, scalar costs, matrix costs and class divisor. -/
def terms : ℕ → ℕ → ℕ → Terms
  | 0,0,0 => ⟨(100 * ((B.pl 0) * (B.ppg false 0 0))),
      (400000000 * ((B.mt false 0) * 1)),
      (lin1 (B.pm false 0) (B.vg false 0 0)), 40000000000⟩
  | 0,0,1 => ⟨(100 * ((B.pl 0) * (B.ppg false 0 1))),
      (400000000 * ((B.mt false 0) * 2)),
      (lin1 (B.pm false 0) (B.vg false 0 1)), 80000000000⟩
  | 0,0,2 => ⟨(100 * ((B.pl 0) * (B.ppg false 0 2))),
      (400000000 * ((B.mt false 0) * 1)),
      (lin1 (B.pm false 0) (B.vg false 0 2)), 40000000000⟩
  | 0,1,0 => ⟨(100 * (((B.pl 0) * (B.ppg false 1 0)) + ((B.pl 1) * (B.ppg false 0 0)))),
      (400000000 * (((B.mt false 0) * 2) + ((B.mt false 1) * 1))),
      (lin2 (B.pm false 0) (B.vg false 1 0) (B.pm false 1) (B.vg false 0 0)), 160000000000⟩
  | 0,1,1 => ⟨(100 * (((B.pl 0) * (B.ppg false 1 1)) + ((B.pl 1) * (B.ppg false 0 1)))),
      (400000000 * (((B.mt false 0) * 4) + ((B.mt false 1) * 2))),
      (lin2 (B.pm false 0) (B.vg false 1 1) (B.pm false 1) (B.vg false 0 1)), 320000000000⟩
  | 0,1,2 => ⟨(100 * (((B.pl 0) * (B.ppg false 1 2)) + ((B.pl 1) * (B.ppg false 0 2)))),
      (400000000 * (((B.mt false 0) * 2) + ((B.mt false 1) * 1))),
      (lin2 (B.pm false 0) (B.vg false 1 2) (B.pm false 1) (B.vg false 0 2)), 160000000000⟩
  | 0,2,0 => ⟨(100 * ((((B.pl 0) * (B.ppg false 2 0)) + ((B.pl 1) * (B.ppg false 1 0))) + ((B.pl 2) * (B.ppg false 0 0)))),
      (400000000 * ((((B.mt false 0) * 1) + ((B.mt false 1) * 2)) + ((B.mt false 2) * 1))),
      (lin3 (B.pm false 0) (B.vg false 2 0) (B.pm false 1) (B.vg false 1 0) (B.pm false 2) (B.vg false 0 0)), 240000000000⟩
  | 0,2,1 => ⟨(100 * ((((B.pl 0) * (B.ppg false 2 1)) + ((B.pl 1) * (B.ppg false 1 1))) + ((B.pl 2) * (B.ppg false 0 1)))),
      (400000000 * ((((B.mt false 0) * 2) + ((B.mt false 1) * 4)) + ((B.mt false 2) * 2))),
      (lin3 (B.pm false 0) (B.vg false 2 1) (B.pm false 1) (B.vg false 1 1) (B.pm false 2) (B.vg false 0 1)), 480000000000⟩
  | 0,2,2 => ⟨(100 * ((((B.pl 0) * (B.ppg false 2 2)) + ((B.pl 1) * (B.ppg false 1 2))) + ((B.pl 2) * (B.ppg false 0 2)))),
      (400000000 * ((((B.mt false 0) * 1) + ((B.mt false 1) * 2)) + ((B.mt false 2) * 1))),
      (lin3 (B.pm false 0) (B.vg false 2 2) (B.pm false 1) (B.vg false 1 2) (B.pm false 2) (B.vg false 0 2)), 240000000000⟩
  | 0,3,0 => ⟨(100 * (((B.pl 1) * (B.ppg false 2 0)) + ((B.pl 2) * (B.ppg false 1 0)))),
      (400000000 * (((B.mt false 1) * 1) + ((B.mt false 2) * 2))),
      (lin2 (B.pm false 1) (B.vg false 2 0) (B.pm false 2) (B.vg false 1 0)), 160000000000⟩
  | 0,3,1 => ⟨(100 * (((B.pl 1) * (B.ppg false 2 1)) + ((B.pl 2) * (B.ppg false 1 1)))),
      (400000000 * (((B.mt false 1) * 2) + ((B.mt false 2) * 4))),
      (lin2 (B.pm false 1) (B.vg false 2 1) (B.pm false 2) (B.vg false 1 1)), 320000000000⟩
  | 0,3,2 => ⟨(100 * (((B.pl 1) * (B.ppg false 2 2)) + ((B.pl 2) * (B.ppg false 1 2)))),
      (400000000 * (((B.mt false 1) * 1) + ((B.mt false 2) * 2))),
      (lin2 (B.pm false 1) (B.vg false 2 2) (B.pm false 2) (B.vg false 1 2)), 160000000000⟩
  | 0,4,0 => ⟨(100 * ((B.pl 2) * (B.ppg false 2 0))),
      (400000000 * ((B.mt false 2) * 1)),
      (lin1 (B.pm false 2) (B.vg false 2 0)), 40000000000⟩
  | 0,4,1 => ⟨(100 * ((B.pl 2) * (B.ppg false 2 1))),
      (400000000 * ((B.mt false 2) * 2)),
      (lin1 (B.pm false 2) (B.vg false 2 1)), 80000000000⟩
  | 0,4,2 => ⟨(100 * ((B.pl 2) * (B.ppg false 2 2))),
      (400000000 * ((B.mt false 2) * 1)),
      (lin1 (B.pm false 2) (B.vg false 2 2)), 40000000000⟩
  | 1,0,0 => ⟨(100 * (((B.pl 0) * (B.ppg true 0 0)) + ((B.pl 0) * (B.ppg false 0 0)))),
      (400000000 * (((B.mt false 0) * 1) + ((B.mt true 0) * 1))),
      (lin2 (B.pm false 0) (B.vg true 0 0) (B.pm true 0) (B.vg false 0 0)), 80000000000⟩
  | 1,0,1 => ⟨(100 * (((B.pl 0) * (B.ppg true 0 1)) + ((B.pl 0) * (B.ppg false 0 1)))),
      (400000000 * (((B.mt false 0) * 2) + ((B.mt true 0) * 2))),
      (lin2 (B.pm false 0) (B.vg true 0 1) (B.pm true 0) (B.vg false 0 1)), 160000000000⟩
  | 1,0,2 => ⟨(100 * (((B.pl 0) * (B.ppg true 0 2)) + ((B.pl 0) * (B.ppg false 0 2)))),
      (400000000 * (((B.mt false 0) * 1) + ((B.mt true 0) * 1))),
      (lin2 (B.pm false 0) (B.vg true 0 2) (B.pm true 0) (B.vg false 0 2)), 80000000000⟩
  | 1,1,0 => ⟨(100 * (((((B.pl 0) * (B.ppg true 1 0)) + ((B.pl 1) * (B.ppg true 0 0))) + ((B.pl 0) * (B.ppg false 1 0))) + ((B.pl 1) * (B.ppg false 0 0)))),
      (400000000 * (((((B.mt false 0) * 2) + ((B.mt false 1) * 1)) + ((B.mt true 0) * 2)) + ((B.mt true 1) * 1))),
      (lin4 (B.pm false 0) (B.vg true 1 0) (B.pm false 1) (B.vg true 0 0) (B.pm true 0) (B.vg false 1 0) (B.pm true 1) (B.vg false 0 0)), 320000000000⟩
  | 1,1,1 => ⟨(100 * (((((B.pl 0) * (B.ppg true 1 1)) + ((B.pl 1) * (B.ppg true 0 1))) + ((B.pl 0) * (B.ppg false 1 1))) + ((B.pl 1) * (B.ppg false 0 1)))),
      (400000000 * (((((B.mt false 0) * 4) + ((B.mt false 1) * 2)) + ((B.mt true 0) * 4)) + ((B.mt true 1) * 2))),
      (lin4 (B.pm false 0) (B.vg true 1 1) (B.pm false 1) (B.vg true 0 1) (B.pm true 0) (B.vg false 1 1) (B.pm true 1) (B.vg false 0 1)), 640000000000⟩
  | 1,1,2 => ⟨(100 * (((((B.pl 0) * (B.ppg true 1 2)) + ((B.pl 1) * (B.ppg true 0 2))) + ((B.pl 0) * (B.ppg false 1 2))) + ((B.pl 1) * (B.ppg false 0 2)))),
      (400000000 * (((((B.mt false 0) * 2) + ((B.mt false 1) * 1)) + ((B.mt true 0) * 2)) + ((B.mt true 1) * 1))),
      (lin4 (B.pm false 0) (B.vg true 1 2) (B.pm false 1) (B.vg true 0 2) (B.pm true 0) (B.vg false 1 2) (B.pm true 1) (B.vg false 0 2)), 320000000000⟩
  | 1,2,0 => ⟨(100 * (((((((B.pl 0) * (B.ppg true 2 0)) + ((B.pl 1) * (B.ppg true 1 0))) + ((B.pl 2) * (B.ppg true 0 0))) + ((B.pl 0) * (B.ppg false 2 0))) + ((B.pl 1) * (B.ppg false 1 0))) + ((B.pl 2) * (B.ppg false 0 0)))),
      (400000000 * (((((((B.mt false 0) * 1) + ((B.mt false 1) * 2)) + ((B.mt false 2) * 1)) + ((B.mt true 0) * 1)) + ((B.mt true 1) * 2)) + ((B.mt true 2) * 1))),
      (lin6 (B.pm false 0) (B.vg true 2 0) (B.pm false 1) (B.vg true 1 0) (B.pm false 2) (B.vg true 0 0) (B.pm true 0) (B.vg false 2 0) (B.pm true 1) (B.vg false 1 0) (B.pm true 2) (B.vg false 0 0)), 480000000000⟩
  | 1,2,1 => ⟨(100 * (((((((B.pl 0) * (B.ppg true 2 1)) + ((B.pl 1) * (B.ppg true 1 1))) + ((B.pl 2) * (B.ppg true 0 1))) + ((B.pl 0) * (B.ppg false 2 1))) + ((B.pl 1) * (B.ppg false 1 1))) + ((B.pl 2) * (B.ppg false 0 1)))),
      (400000000 * (((((((B.mt false 0) * 2) + ((B.mt false 1) * 4)) + ((B.mt false 2) * 2)) + ((B.mt true 0) * 2)) + ((B.mt true 1) * 4)) + ((B.mt true 2) * 2))),
      (lin6 (B.pm false 0) (B.vg true 2 1) (B.pm false 1) (B.vg true 1 1) (B.pm false 2) (B.vg true 0 1) (B.pm true 0) (B.vg false 2 1) (B.pm true 1) (B.vg false 1 1) (B.pm true 2) (B.vg false 0 1)), 960000000000⟩
  | 1,2,2 => ⟨(100 * (((((((B.pl 0) * (B.ppg true 2 2)) + ((B.pl 1) * (B.ppg true 1 2))) + ((B.pl 2) * (B.ppg true 0 2))) + ((B.pl 0) * (B.ppg false 2 2))) + ((B.pl 1) * (B.ppg false 1 2))) + ((B.pl 2) * (B.ppg false 0 2)))),
      (400000000 * (((((((B.mt false 0) * 1) + ((B.mt false 1) * 2)) + ((B.mt false 2) * 1)) + ((B.mt true 0) * 1)) + ((B.mt true 1) * 2)) + ((B.mt true 2) * 1))),
      (lin6 (B.pm false 0) (B.vg true 2 2) (B.pm false 1) (B.vg true 1 2) (B.pm false 2) (B.vg true 0 2) (B.pm true 0) (B.vg false 2 2) (B.pm true 1) (B.vg false 1 2) (B.pm true 2) (B.vg false 0 2)), 480000000000⟩
  | 1,3,0 => ⟨(100 * (((((B.pl 1) * (B.ppg true 2 0)) + ((B.pl 2) * (B.ppg true 1 0))) + ((B.pl 1) * (B.ppg false 2 0))) + ((B.pl 2) * (B.ppg false 1 0)))),
      (400000000 * (((((B.mt false 1) * 1) + ((B.mt false 2) * 2)) + ((B.mt true 1) * 1)) + ((B.mt true 2) * 2))),
      (lin4 (B.pm false 1) (B.vg true 2 0) (B.pm false 2) (B.vg true 1 0) (B.pm true 1) (B.vg false 2 0) (B.pm true 2) (B.vg false 1 0)), 320000000000⟩
  | 1,3,1 => ⟨(100 * (((((B.pl 1) * (B.ppg true 2 1)) + ((B.pl 2) * (B.ppg true 1 1))) + ((B.pl 1) * (B.ppg false 2 1))) + ((B.pl 2) * (B.ppg false 1 1)))),
      (400000000 * (((((B.mt false 1) * 2) + ((B.mt false 2) * 4)) + ((B.mt true 1) * 2)) + ((B.mt true 2) * 4))),
      (lin4 (B.pm false 1) (B.vg true 2 1) (B.pm false 2) (B.vg true 1 1) (B.pm true 1) (B.vg false 2 1) (B.pm true 2) (B.vg false 1 1)), 640000000000⟩
  | 1,3,2 => ⟨(100 * (((((B.pl 1) * (B.ppg true 2 2)) + ((B.pl 2) * (B.ppg true 1 2))) + ((B.pl 1) * (B.ppg false 2 2))) + ((B.pl 2) * (B.ppg false 1 2)))),
      (400000000 * (((((B.mt false 1) * 1) + ((B.mt false 2) * 2)) + ((B.mt true 1) * 1)) + ((B.mt true 2) * 2))),
      (lin4 (B.pm false 1) (B.vg true 2 2) (B.pm false 2) (B.vg true 1 2) (B.pm true 1) (B.vg false 2 2) (B.pm true 2) (B.vg false 1 2)), 320000000000⟩
  | 1,4,0 => ⟨(100 * (((B.pl 2) * (B.ppg true 2 0)) + ((B.pl 2) * (B.ppg false 2 0)))),
      (400000000 * (((B.mt false 2) * 1) + ((B.mt true 2) * 1))),
      (lin2 (B.pm false 2) (B.vg true 2 0) (B.pm true 2) (B.vg false 2 0)), 80000000000⟩
  | 1,4,1 => ⟨(100 * (((B.pl 2) * (B.ppg true 2 1)) + ((B.pl 2) * (B.ppg false 2 1)))),
      (400000000 * (((B.mt false 2) * 2) + ((B.mt true 2) * 2))),
      (lin2 (B.pm false 2) (B.vg true 2 1) (B.pm true 2) (B.vg false 2 1)), 160000000000⟩
  | 1,4,2 => ⟨(100 * (((B.pl 2) * (B.ppg true 2 2)) + ((B.pl 2) * (B.ppg false 2 2)))),
      (400000000 * (((B.mt false 2) * 1) + ((B.mt true 2) * 1))),
      (lin2 (B.pm false 2) (B.vg true 2 2) (B.pm true 2) (B.vg false 2 2)), 80000000000⟩
  | 2,0,0 => ⟨(100 * ((B.pl 0) * (B.ppg true 0 0))),
      (400000000 * ((B.mt true 0) * 1)),
      (lin1 (B.pm true 0) (B.vg true 0 0)), 40000000000⟩
  | 2,0,1 => ⟨(100 * ((B.pl 0) * (B.ppg true 0 1))),
      (400000000 * ((B.mt true 0) * 2)),
      (lin1 (B.pm true 0) (B.vg true 0 1)), 80000000000⟩
  | 2,0,2 => ⟨(100 * ((B.pl 0) * (B.ppg true 0 2))),
      (400000000 * ((B.mt true 0) * 1)),
      (lin1 (B.pm true 0) (B.vg true 0 2)), 40000000000⟩
  | 2,1,0 => ⟨(100 * (((B.pl 0) * (B.ppg true 1 0)) + ((B.pl 1) * (B.ppg true 0 0)))),
      (400000000 * (((B.mt true 0) * 2) + ((B.mt true 1) * 1))),
      (lin2 (B.pm true 0) (B.vg true 1 0) (B.pm true 1) (B.vg true 0 0)), 160000000000⟩
  | 2,1,1 => ⟨(100 * (((B.pl 0) * (B.ppg true 1 1)) + ((B.pl 1) * (B.ppg true 0 1)))),
      (400000000 * (((B.mt true 0) * 4) + ((B.mt true 1) * 2))),
      (lin2 (B.pm true 0) (B.vg true 1 1) (B.pm true 1) (B.vg true 0 1)), 320000000000⟩
  | 2,1,2 => ⟨(100 * (((B.pl 0) * (B.ppg true 1 2)) + ((B.pl 1) * (B.ppg true 0 2)))),
      (400000000 * (((B.mt true 0) * 2) + ((B.mt true 1) * 1))),
      (lin2 (B.pm true 0) (B.vg true 1 2) (B.pm true 1) (B.vg true 0 2)), 160000000000⟩
  | 2,2,0 => ⟨(100 * ((((B.pl 0) * (B.ppg true 2 0)) + ((B.pl 1) * (B.ppg true 1 0))) + ((B.pl 2) * (B.ppg true 0 0)))),
      (400000000 * ((((B.mt true 0) * 1) + ((B.mt true 1) * 2)) + ((B.mt true 2) * 1))),
      (lin3 (B.pm true 0) (B.vg true 2 0) (B.pm true 1) (B.vg true 1 0) (B.pm true 2) (B.vg true 0 0)), 240000000000⟩
  | 2,2,1 => ⟨(100 * ((((B.pl 0) * (B.ppg true 2 1)) + ((B.pl 1) * (B.ppg true 1 1))) + ((B.pl 2) * (B.ppg true 0 1)))),
      (400000000 * ((((B.mt true 0) * 2) + ((B.mt true 1) * 4)) + ((B.mt true 2) * 2))),
      (lin3 (B.pm true 0) (B.vg true 2 1) (B.pm true 1) (B.vg true 1 1) (B.pm true 2) (B.vg true 0 1)), 480000000000⟩
  | 2,2,2 => ⟨(100 * ((((B.pl 0) * (B.ppg true 2 2)) + ((B.pl 1) * (B.ppg true 1 2))) + ((B.pl 2) * (B.ppg true 0 2)))),
      (400000000 * ((((B.mt true 0) * 1) + ((B.mt true 1) * 2)) + ((B.mt true 2) * 1))),
      (lin3 (B.pm true 0) (B.vg true 2 2) (B.pm true 1) (B.vg true 1 2) (B.pm true 2) (B.vg true 0 2)), 240000000000⟩
  | 2,3,0 => ⟨(100 * (((B.pl 1) * (B.ppg true 2 0)) + ((B.pl 2) * (B.ppg true 1 0)))),
      (400000000 * (((B.mt true 1) * 1) + ((B.mt true 2) * 2))),
      (lin2 (B.pm true 1) (B.vg true 2 0) (B.pm true 2) (B.vg true 1 0)), 160000000000⟩
  | 2,3,1 => ⟨(100 * (((B.pl 1) * (B.ppg true 2 1)) + ((B.pl 2) * (B.ppg true 1 1)))),
      (400000000 * (((B.mt true 1) * 2) + ((B.mt true 2) * 4))),
      (lin2 (B.pm true 1) (B.vg true 2 1) (B.pm true 2) (B.vg true 1 1)), 320000000000⟩
  | 2,3,2 => ⟨(100 * (((B.pl 1) * (B.ppg true 2 2)) + ((B.pl 2) * (B.ppg true 1 2)))),
      (400000000 * (((B.mt true 1) * 1) + ((B.mt true 2) * 2))),
      (lin2 (B.pm true 1) (B.vg true 2 2) (B.pm true 2) (B.vg true 1 2)), 160000000000⟩
  | 2,4,0 => ⟨(100 * ((B.pl 2) * (B.ppg true 2 0))),
      (400000000 * ((B.mt true 2) * 1)),
      (lin1 (B.pm true 2) (B.vg true 2 0)), 40000000000⟩
  | 2,4,1 => ⟨(100 * ((B.pl 2) * (B.ppg true 2 1))),
      (400000000 * ((B.mt true 2) * 2)),
      (lin1 (B.pm true 2) (B.vg true 2 1)), 80000000000⟩
  | 2,4,2 => ⟨(100 * ((B.pl 2) * (B.ppg true 2 2))),
      (400000000 * ((B.mt true 2) * 1)),
      (lin1 (B.pm true 2) (B.vg true 2 2)), 40000000000⟩
  | _,_,_ => ⟨0, 0, B.e.e000, 1⟩

def ctrl (I T A : ℕ) : SM :=
  let u := B.terms I T A
  rnd u.pos u.neg u.correction u.divisor B.margin

theorem csz_pos {I T A : ℕ} (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    0 < csz I T A := by
  interval_cases I <;> interval_cases T <;> interval_cases A <;> norm_num [csz, Nat.choose]

theorem denominator {I T A : ℕ} (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    ((B.terms I T A).divisor : ℝ) = 4 * 100 ^ 5 * csz I T A := by
  interval_cases I <;> interval_cases T <;> interval_cases A <;>
    norm_num [terms, csz, Nat.choose]

theorem numerator (ok : B.Valid) (a b : Fin 8) {I T A : ℕ}
    (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    ((B.terms I T A).pos : ℝ) -
      ((B.terms I T A).neg + (getN (B.terms I T A).correction a b : ℝ)) =
      clsR B.reals (B.entry a b) I T A := by
  rw [cls_eq_conv _ _ I T A hI hT hA]
  interval_cases I <;> interval_cases T <;> interval_cases A
  all_goals
    simp (disch := decide) only [terms, getN_lin1, getN_lin2, getN_lin3, getN_lin4,
      getN_lin6, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pl_real B,
      pm_real B ok, mt_real B ok, ppg_real B ok, vg_real B ok]
    simp only [convR, Fintype.sum_bool, sum_range_succ, sum_range_zero, bN, CNTR]
    norm_num
    ring

/-- Entrywise soundness of the scaled rounding for a class. -/
theorem ctrl_le (ok : B.Valid) (a b : Fin 8) {I T A : ℕ}
    (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    valM (B.ctrl I T A) a b ≤ clsR B.reals (B.entry a b) I T A / (4 * 100 ^ 5 * csz I T A)
      - B.margin := by
  have d := B.denominator hI hT hA
  have hp : 0 < (B.terms I T A).divisor := by
    have h : (0 : ℝ) < (B.terms I T A).divisor := by
      rw [d]; exact mul_pos (by norm_num) (csz_pos hI hT hA)
    exact_mod_cast h
  rw [← B.numerator ok a b hI hT hA, ← d]
  exact valM_rnd_le _ _ _ _ _ hp a b

end IntBox
end Reservations.Exterior.CertKernel
