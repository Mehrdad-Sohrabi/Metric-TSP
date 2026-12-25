import Reservations.CertClass
import Reservations.CertRound

/-!
# Integer data and real-valued controls for a single box

The arithmetic here is evaluated at a pair of matrix indices. Every
natural subtraction is checked against explicit range bounds. The
convolution factors of the integer implementation are identified with
the corresponding factors of `convR` before rounding.
-/

namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- Data at the opposite faces of one parameter box, in the integral
units used by `ctrls`. -/
structure IntBox where
  p : Bool → ℕ
  m : Bool → ℕ
  d : Bool → ℕ
  t : Bool → ℕ
  A : ℕ
  Y : Bool → Bool → ℕ
  Z : Bool → Bool → ℕ
  e : EM
  margin : ℕ

namespace IntBox
variable (B : IntBox)

structure Valid : Prop where
  d_le : ∀ i, B.d i ≤ 100
  m_ge : ∀ h, 100 ≤ B.m h
  A_le : B.A ≤ 100000000
  Y_le : ∀ u t, B.Y u t ≤ 200
  Z_le : ∀ v x, B.Z v x ≤ 200

def reals : BoxR :=
  ⟨B.p false, B.p true, B.m false, B.m true, B.d false, B.d true,
   B.t false, B.t true, B.A, fun u t => B.Y u t, fun v x => B.Z v x⟩

def entry (a b : Fin 8) : Bool → Bool → Bool → ℝ
  | false,false,false => getN B.e.e000 a b
  | false,false,true  => getN B.e.e001 a b
  | false,true,false  => getN B.e.e010 a b
  | false,true,true   => getN B.e.e011 a b
  | true,false,false  => getN B.e.e100 a b
  | true,false,true   => getN B.e.e101 a b
  | true,true,false   => getN B.e.e110 a b
  | true,true,true    => getN B.e.e111 a b

theorem real_d (i : Bool) : dS B.reals i = ↑(B.d i) := by cases i <;> rfl
theorem real_m (h : Bool) : mS B.reals h = ↑(B.m h) := by cases h <;> rfl
theorem real_p (l : Bool) : pS B.reals l = ↑(B.p l) := by cases l <;> rfl
theorem real_t (l : Bool) : tS B.reals l = ↑(B.t l) := by cases l <;> rfl

def pp (j t x u v : Bool) : ℕ :=
  let ca := (200 - B.Y u t) * (200 - B.Z v x)
  400000000000000 - B.d j * (ca * B.A)

def vl (j t x u v : Bool) : M :=
  let y := B.Y u t
  let z := B.Z v x
  let ca := (200-y) * (200-z)
  let cb := (200-y) * z
  let cc := y * (200-z)
  let cf := y * z
  let P₀ := lin4 ca B.e.e000 cb B.e.e001 cc B.e.e010 cf B.e.e011
  let P₁ := lin4 ca B.e.e100 cb B.e.e101 cc B.e.e110 cf B.e.e111
  lin2 (100 - B.d j) P₀ (B.d j) P₁

theorem pp_real (ok : B.Valid) (j t x u v : Bool) :
    (B.pp j t x u v : ℝ) = ppR B.reals j t x u v := by
  have hle : B.d j * ((200 - B.Y u t) * (200 - B.Z v x) * B.A) ≤ 400000000000000 :=
    Nat.mul_le_mul (ok.d_le j)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le 200 _) (Nat.sub_le 200 _)) ok.A_le)
  unfold pp ppR
  simp only [real_d, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub (ok.Y_le _ _),
    Nat.cast_sub (ok.Z_le _ _), Nat.cast_ofNat]
  simp only [reals]
  ring

theorem vl_real (ok : B.Valid) (j t x u v : Bool) (a b : Fin 8) :
    (getN (B.vl j t x u v) a b : ℝ) = valsR B.reals (B.entry a b) j t x u v := by
  simp only [vl, getN_lin2, getN_lin4, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (ok.d_le _),
    Nat.cast_sub (ok.Y_le _ _), Nat.cast_sub (ok.Z_le _ _), Nat.cast_ofNat, valsR, real_d]
  rfl

def pm (i : Bool) : ℕ → ℕ
  | 0 => B.p false * (B.m false - B.d i)
  | 1 => B.p false * (B.m true - B.d i) + B.p true * (B.m false - B.d i)
  | _ => B.p true * (B.m true - B.d i)

def mt (i : Bool) : ℕ → ℕ
  | 0 => (B.m false - B.d i) * B.t false
  | 1 => (B.m true - B.d i) * B.t false + (B.m false - B.d i) * B.t true
  | _ => (B.m true - B.d i) * B.t true

def pl : ℕ → ℕ
  | 0 => B.p false
  | 1 => B.p false + B.p true
  | _ => B.p true

theorem pm_real (ok : B.Valid) (i : Bool) {L : ℕ} (hL : L ≤ 2) :
    (B.pm i L : ℝ) = PMR B.reals i L := by
  have h (k : Bool) := (ok.d_le i).trans (ok.m_ge k)
  interval_cases L <;>
    simp only [pm, PMR, Fintype.sum_bool, bN, real_p, real_m, real_d, Nat.cast_add,
      Nat.cast_mul, Nat.cast_sub (h _)] <;> norm_num; ring

theorem mt_real (ok : B.Valid) (i : Bool) {L : ℕ} (hL : L ≤ 2) :
    (B.mt i L : ℝ) = MTR B.reals i L := by
  have h (k : Bool) := (ok.d_le i).trans (ok.m_ge k)
  interval_cases L <;>
    simp only [mt, MTR, Fintype.sum_bool, bN, real_t, real_m, real_d, Nat.cast_add,
      Nat.cast_mul, Nat.cast_sub (h _)] <;> norm_num; ring

theorem pl_real {L : ℕ} (hL : L ≤ 2) : (B.pl L : ℝ) = PLR B.reals L := by
  interval_cases L <;>
    simp only [pl, PLR, Fintype.sum_bool, bN, real_p, Nat.cast_add] <;> norm_num; ring

def vg (j : Bool) : ℕ → ℕ → M
  | 0,0 => B.vl j false false false false
  | 0,1 => add2 (B.vl j false false false true) (B.vl j false false true false)
  | 0,_ => B.vl j false false true true
  | 1,0 => add2 (B.vl j false true false false) (B.vl j true false false false)
  | 1,1 => add4 (B.vl j false true false true) (B.vl j false true true false)
             (B.vl j true false false true) (B.vl j true false true false)
  | 1,_ => add2 (B.vl j false true true true) (B.vl j true false true true)
  | _,0 => B.vl j true true false false
  | _,1 => add2 (B.vl j true true false true) (B.vl j true true true false)
  | _,_ => B.vl j true true true true

def ppg (j : Bool) : ℕ → ℕ → ℕ
  | 0,0 => B.pp j false false false false
  | 0,1 => B.pp j false false false true + B.pp j false false true false
  | 0,_ => B.pp j false false true true
  | 1,0 => B.pp j false true false false + B.pp j true false false false
  | 1,1 => B.pp j false true false true + B.pp j false true true false +
             B.pp j true false false true + B.pp j true false true false
  | 1,_ => B.pp j false true true true + B.pp j true false true true
  | _,0 => B.pp j true true false false
  | _,1 => B.pp j true true false true + B.pp j true true true false
  | _,_ => B.pp j true true true true

theorem vg_real (ok : B.Valid) (j : Bool) {T A : ℕ} (hT : T ≤ 2) (hA : A ≤ 2) (a b : Fin 8) :
    (getN (B.vg j T A) a b : ℝ) = VGR B.reals (B.entry a b) j T A := by
  interval_cases T <;> interval_cases A <;>
    simp only [vg, getN_add2, getN_add4, Nat.cast_add, vl_real B ok, VGR, Fintype.sum_bool, bN]
      <;> norm_num <;> ring

theorem ppg_real (ok : B.Valid) (j : Bool) {T A : ℕ} (hT : T ≤ 2) (hA : A ≤ 2) :
    (B.ppg j T A : ℝ) = PPGR B.reals j T A := by
  interval_cases T <;> interval_cases A <;>
    simp only [ppg, Nat.cast_add, pp_real B ok, PPGR, Fintype.sum_bool, bN] <;> norm_num <;> ring

end IntBox
end Reservations.Exterior.CertKernel
