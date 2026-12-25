import Reservations.UltraLin

/-!
# Bernstein controls on a single packed matrix

The scalar parts and denominators are the original integer terms.
The correction uses the packed linear combinations with the same
coefficients, ordered as in the kernel evaluator.
-/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable (B : IntBox) (e : PackEM)

def vl (j t x u v : Bool) : ℕ :=
  let y := B.Y u t
  let z := B.Z v x
  let ca := (200-y) * (200-z)
  let cb := (200-y) * z
  let cc := y * (200-z)
  let cf := y * z
  let P₀ := lin4 ca e.e000 cb e.e001 cc e.e010 cf e.e011
  let P₁ := lin4 ca e.e100 cb e.e101 cc e.e110 cf e.e111
  lin2 (100 - B.d j) P₀ (B.d j) P₁

def vg (j : Bool) : ℕ → ℕ → ℕ
  | 0,0 => vl B e j false false false false
  | 0,1 => add2 (vl B e j false false false true) (vl B e j false false true false)
  | 0,_ => vl B e j false false true true
  | 1,0 => add2 (vl B e j false true false false) (vl B e j true false false false)
  | 1,1 => add4 (vl B e j false true false true) (vl B e j false true true false)
             (vl B e j true false false true) (vl B e j true false true false)
  | 1,_ => add2 (vl B e j false true true true) (vl B e j true false true true)
  | _,0 => vl B e j true true false false
  | _,1 => add2 (vl B e j true true false true) (vl B e j true true true false)
  | _,_ => vl B e j true true true true

theorem vl_covers (rep : Represents e B.e) (j t x u v : Bool) :
    Covers (vl B e j t x u v) (B.vl j t x u v) := by
  unfold vl IntBox.vl
  exact Covers.lin2 _ _
    (Covers.lin4 _ _ _ _ rep.e000 rep.e001 rep.e010 rep.e011)
    (Covers.lin4 _ _ _ _ rep.e100 rep.e101 rep.e110 rep.e111)

theorem vg_covers (rep : Represents e B.e) (j : Bool) (T A : ℕ) :
    Covers (vg B e j T A) (B.vg j T A) := by
  match T, A with
  | 0,0 => exact vl_covers B e rep _ _ _ _ _
  | 0,1 => exact Covers.add2 (vl_covers B e rep _ _ _ _ _) (vl_covers B e rep _ _ _ _ _)
  | 0,_+2 => exact vl_covers B e rep _ _ _ _ _
  | 1,0 => exact Covers.add2 (vl_covers B e rep _ _ _ _ _) (vl_covers B e rep _ _ _ _ _)
  | 1,1 => exact Covers.add4 (vl_covers B e rep _ _ _ _ _) (vl_covers B e rep _ _ _ _ _)
                           (vl_covers B e rep _ _ _ _ _) (vl_covers B e rep _ _ _ _ _)
  | 1,_+2 => exact Covers.add2 (vl_covers B e rep _ _ _ _ _) (vl_covers B e rep _ _ _ _ _)
  | _+2,0 => exact vl_covers B e rep _ _ _ _ _
  | _+2,1 => exact Covers.add2 (vl_covers B e rep _ _ _ _ _) (vl_covers B e rep _ _ _ _ _)
  | _+2,_+2 => exact vl_covers B e rep _ _ _ _ _

def correction : ℕ → ℕ → ℕ → ℕ
  | 0,0,0 => lin1 (B.pm false 0) (vg B e false 0 0)
  | 0,0,1 => lin1 (B.pm false 0) (vg B e false 0 1)
  | 0,0,2 => lin1 (B.pm false 0) (vg B e false 0 2)
  | 0,1,0 => lin2 (B.pm false 0) (vg B e false 1 0) (B.pm false 1) (vg B e false 0 0)
  | 0,1,1 => lin2 (B.pm false 0) (vg B e false 1 1) (B.pm false 1) (vg B e false 0 1)
  | 0,1,2 => lin2 (B.pm false 0) (vg B e false 1 2) (B.pm false 1) (vg B e false 0 2)
  | 0,2,0 => lin3 (B.pm false 0) (vg B e false 2 0) (B.pm false 1) (vg B e false 1 0) (B.pm false 2) (vg B e false 0 0)
  | 0,2,1 => lin3 (B.pm false 0) (vg B e false 2 1) (B.pm false 1) (vg B e false 1 1) (B.pm false 2) (vg B e false 0 1)
  | 0,2,2 => lin3 (B.pm false 0) (vg B e false 2 2) (B.pm false 1) (vg B e false 1 2) (B.pm false 2) (vg B e false 0 2)
  | 0,3,0 => lin2 (B.pm false 1) (vg B e false 2 0) (B.pm false 2) (vg B e false 1 0)
  | 0,3,1 => lin2 (B.pm false 1) (vg B e false 2 1) (B.pm false 2) (vg B e false 1 1)
  | 0,3,2 => lin2 (B.pm false 1) (vg B e false 2 2) (B.pm false 2) (vg B e false 1 2)
  | 0,4,0 => lin1 (B.pm false 2) (vg B e false 2 0)
  | 0,4,1 => lin1 (B.pm false 2) (vg B e false 2 1)
  | 0,4,2 => lin1 (B.pm false 2) (vg B e false 2 2)
  | 1,0,0 => lin2 (B.pm false 0) (vg B e true 0 0) (B.pm true 0) (vg B e false 0 0)
  | 1,0,1 => lin2 (B.pm false 0) (vg B e true 0 1) (B.pm true 0) (vg B e false 0 1)
  | 1,0,2 => lin2 (B.pm false 0) (vg B e true 0 2) (B.pm true 0) (vg B e false 0 2)
  | 1,1,0 => lin4 (B.pm false 0) (vg B e true 1 0) (B.pm false 1) (vg B e true 0 0) (B.pm true 0) (vg B e false 1 0) (B.pm true 1) (vg B e false 0 0)
  | 1,1,1 => lin4 (B.pm false 0) (vg B e true 1 1) (B.pm false 1) (vg B e true 0 1) (B.pm true 0) (vg B e false 1 1) (B.pm true 1) (vg B e false 0 1)
  | 1,1,2 => lin4 (B.pm false 0) (vg B e true 1 2) (B.pm false 1) (vg B e true 0 2) (B.pm true 0) (vg B e false 1 2) (B.pm true 1) (vg B e false 0 2)
  | 1,2,0 => lin6 (B.pm false 0) (vg B e true 2 0) (B.pm false 1) (vg B e true 1 0) (B.pm false 2) (vg B e true 0 0) (B.pm true 0) (vg B e false 2 0) (B.pm true 1) (vg B e false 1 0) (B.pm true 2) (vg B e false 0 0)
  | 1,2,1 => lin6 (B.pm false 0) (vg B e true 2 1) (B.pm false 1) (vg B e true 1 1) (B.pm false 2) (vg B e true 0 1) (B.pm true 0) (vg B e false 2 1) (B.pm true 1) (vg B e false 1 1) (B.pm true 2) (vg B e false 0 1)
  | 1,2,2 => lin6 (B.pm false 0) (vg B e true 2 2) (B.pm false 1) (vg B e true 1 2) (B.pm false 2) (vg B e true 0 2) (B.pm true 0) (vg B e false 2 2) (B.pm true 1) (vg B e false 1 2) (B.pm true 2) (vg B e false 0 2)
  | 1,3,0 => lin4 (B.pm false 1) (vg B e true 2 0) (B.pm false 2) (vg B e true 1 0) (B.pm true 1) (vg B e false 2 0) (B.pm true 2) (vg B e false 1 0)
  | 1,3,1 => lin4 (B.pm false 1) (vg B e true 2 1) (B.pm false 2) (vg B e true 1 1) (B.pm true 1) (vg B e false 2 1) (B.pm true 2) (vg B e false 1 1)
  | 1,3,2 => lin4 (B.pm false 1) (vg B e true 2 2) (B.pm false 2) (vg B e true 1 2) (B.pm true 1) (vg B e false 2 2) (B.pm true 2) (vg B e false 1 2)
  | 1,4,0 => lin2 (B.pm false 2) (vg B e true 2 0) (B.pm true 2) (vg B e false 2 0)
  | 1,4,1 => lin2 (B.pm false 2) (vg B e true 2 1) (B.pm true 2) (vg B e false 2 1)
  | 1,4,2 => lin2 (B.pm false 2) (vg B e true 2 2) (B.pm true 2) (vg B e false 2 2)
  | 2,0,0 => lin1 (B.pm true 0) (vg B e true 0 0)
  | 2,0,1 => lin1 (B.pm true 0) (vg B e true 0 1)
  | 2,0,2 => lin1 (B.pm true 0) (vg B e true 0 2)
  | 2,1,0 => lin2 (B.pm true 0) (vg B e true 1 0) (B.pm true 1) (vg B e true 0 0)
  | 2,1,1 => lin2 (B.pm true 0) (vg B e true 1 1) (B.pm true 1) (vg B e true 0 1)
  | 2,1,2 => lin2 (B.pm true 0) (vg B e true 1 2) (B.pm true 1) (vg B e true 0 2)
  | 2,2,0 => lin3 (B.pm true 0) (vg B e true 2 0) (B.pm true 1) (vg B e true 1 0) (B.pm true 2) (vg B e true 0 0)
  | 2,2,1 => lin3 (B.pm true 0) (vg B e true 2 1) (B.pm true 1) (vg B e true 1 1) (B.pm true 2) (vg B e true 0 1)
  | 2,2,2 => lin3 (B.pm true 0) (vg B e true 2 2) (B.pm true 1) (vg B e true 1 2) (B.pm true 2) (vg B e true 0 2)
  | 2,3,0 => lin2 (B.pm true 1) (vg B e true 2 0) (B.pm true 2) (vg B e true 1 0)
  | 2,3,1 => lin2 (B.pm true 1) (vg B e true 2 1) (B.pm true 2) (vg B e true 1 1)
  | 2,3,2 => lin2 (B.pm true 1) (vg B e true 2 2) (B.pm true 2) (vg B e true 1 2)
  | 2,4,0 => lin1 (B.pm true 2) (vg B e true 2 0)
  | 2,4,1 => lin1 (B.pm true 2) (vg B e true 2 1)
  | 2,4,2 => lin1 (B.pm true 2) (vg B e true 2 2)
  | _,_,_ => e.e000

theorem correction_covers (rep : Represents e B.e) {I T A : ℕ}
    (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    Covers (correction B e I T A) (B.terms I T A).correction := by
  interval_cases I <;> interval_cases T <;> interval_cases A
  · exact Covers.lin1 _
      (vg_covers B e rep false 0 0)
  · exact Covers.lin1 _
      (vg_covers B e rep false 0 1)
  · exact Covers.lin1 _
      (vg_covers B e rep false 0 2)
  · exact Covers.lin2 _ _
      (vg_covers B e rep false 1 0)
      (vg_covers B e rep false 0 0)
  · exact Covers.lin2 _ _
      (vg_covers B e rep false 1 1)
      (vg_covers B e rep false 0 1)
  · exact Covers.lin2 _ _
      (vg_covers B e rep false 1 2)
      (vg_covers B e rep false 0 2)
  · exact Covers.lin3 _ _ _
      (vg_covers B e rep false 2 0)
      (vg_covers B e rep false 1 0)
      (vg_covers B e rep false 0 0)
  · exact Covers.lin3 _ _ _
      (vg_covers B e rep false 2 1)
      (vg_covers B e rep false 1 1)
      (vg_covers B e rep false 0 1)
  · exact Covers.lin3 _ _ _
      (vg_covers B e rep false 2 2)
      (vg_covers B e rep false 1 2)
      (vg_covers B e rep false 0 2)
  · exact Covers.lin2 _ _
      (vg_covers B e rep false 2 0)
      (vg_covers B e rep false 1 0)
  · exact Covers.lin2 _ _
      (vg_covers B e rep false 2 1)
      (vg_covers B e rep false 1 1)
  · exact Covers.lin2 _ _
      (vg_covers B e rep false 2 2)
      (vg_covers B e rep false 1 2)
  · exact Covers.lin1 _
      (vg_covers B e rep false 2 0)
  · exact Covers.lin1 _
      (vg_covers B e rep false 2 1)
  · exact Covers.lin1 _
      (vg_covers B e rep false 2 2)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 0 0)
      (vg_covers B e rep false 0 0)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 0 1)
      (vg_covers B e rep false 0 1)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 0 2)
      (vg_covers B e rep false 0 2)
  · exact Covers.lin4 _ _ _ _
      (vg_covers B e rep true 1 0)
      (vg_covers B e rep true 0 0)
      (vg_covers B e rep false 1 0)
      (vg_covers B e rep false 0 0)
  · exact Covers.lin4 _ _ _ _
      (vg_covers B e rep true 1 1)
      (vg_covers B e rep true 0 1)
      (vg_covers B e rep false 1 1)
      (vg_covers B e rep false 0 1)
  · exact Covers.lin4 _ _ _ _
      (vg_covers B e rep true 1 2)
      (vg_covers B e rep true 0 2)
      (vg_covers B e rep false 1 2)
      (vg_covers B e rep false 0 2)
  · exact Covers.lin6 _ _ _ _ _ _
      (vg_covers B e rep true 2 0)
      (vg_covers B e rep true 1 0)
      (vg_covers B e rep true 0 0)
      (vg_covers B e rep false 2 0)
      (vg_covers B e rep false 1 0)
      (vg_covers B e rep false 0 0)
  · exact Covers.lin6 _ _ _ _ _ _
      (vg_covers B e rep true 2 1)
      (vg_covers B e rep true 1 1)
      (vg_covers B e rep true 0 1)
      (vg_covers B e rep false 2 1)
      (vg_covers B e rep false 1 1)
      (vg_covers B e rep false 0 1)
  · exact Covers.lin6 _ _ _ _ _ _
      (vg_covers B e rep true 2 2)
      (vg_covers B e rep true 1 2)
      (vg_covers B e rep true 0 2)
      (vg_covers B e rep false 2 2)
      (vg_covers B e rep false 1 2)
      (vg_covers B e rep false 0 2)
  · exact Covers.lin4 _ _ _ _
      (vg_covers B e rep true 2 0)
      (vg_covers B e rep true 1 0)
      (vg_covers B e rep false 2 0)
      (vg_covers B e rep false 1 0)
  · exact Covers.lin4 _ _ _ _
      (vg_covers B e rep true 2 1)
      (vg_covers B e rep true 1 1)
      (vg_covers B e rep false 2 1)
      (vg_covers B e rep false 1 1)
  · exact Covers.lin4 _ _ _ _
      (vg_covers B e rep true 2 2)
      (vg_covers B e rep true 1 2)
      (vg_covers B e rep false 2 2)
      (vg_covers B e rep false 1 2)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 2 0)
      (vg_covers B e rep false 2 0)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 2 1)
      (vg_covers B e rep false 2 1)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 2 2)
      (vg_covers B e rep false 2 2)
  · exact Covers.lin1 _
      (vg_covers B e rep true 0 0)
  · exact Covers.lin1 _
      (vg_covers B e rep true 0 1)
  · exact Covers.lin1 _
      (vg_covers B e rep true 0 2)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 1 0)
      (vg_covers B e rep true 0 0)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 1 1)
      (vg_covers B e rep true 0 1)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 1 2)
      (vg_covers B e rep true 0 2)
  · exact Covers.lin3 _ _ _
      (vg_covers B e rep true 2 0)
      (vg_covers B e rep true 1 0)
      (vg_covers B e rep true 0 0)
  · exact Covers.lin3 _ _ _
      (vg_covers B e rep true 2 1)
      (vg_covers B e rep true 1 1)
      (vg_covers B e rep true 0 1)
  · exact Covers.lin3 _ _ _
      (vg_covers B e rep true 2 2)
      (vg_covers B e rep true 1 2)
      (vg_covers B e rep true 0 2)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 2 0)
      (vg_covers B e rep true 1 0)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 2 1)
      (vg_covers B e rep true 1 1)
  · exact Covers.lin2 _ _
      (vg_covers B e rep true 2 2)
      (vg_covers B e rep true 1 2)
  · exact Covers.lin1 _
      (vg_covers B e rep true 2 0)
  · exact Covers.lin1 _
      (vg_covers B e rep true 2 1)
  · exact Covers.lin1 _
      (vg_covers B e rep true 2 2)

end Reservations.Exterior.CertKernel.Ultra
