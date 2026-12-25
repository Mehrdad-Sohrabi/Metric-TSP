import Reservations.CertTransform
import Reservations.CertEntries
import Reservations.ChargeMono

/-!
# The finite comparison at the floor tables

`AtFloor` involves only indices of finite types and rational operations
on the knot and table data. Positivity of the change-of-basis coefficients
preserves the comparison at all larger real means.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset PanelChart
open MatrixLaw (Out)
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

theorem mixWeight_nonneg (a i : Fin 8) : 0 ≤ mixWeight a i := by
  unfold mixWeight
  split_ifs <;> norm_num

theorem physical_anti {v : Knot} (hb : 0 ≤ v.b) (ha : 0 ≤ v.a)
    {M M' : ℝ} (hm : M ≤ M') (o : Out) (a b : Fin 8) :
    physical v M' o a b ≤ physical v M o a b := by
  unfold physical transformed
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (mixWeight_nonneg a i)) (mixWeight_nonneg b j)
  unfold charged
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hb) le_rfl
  unfold MatrixLaw.chg
  split_ifs <;> first | exact le_rfl |
    exact ChargeMono.charge_anti (by norm_num) (by norm_num) ha hm _

def tabulated (T : TB) (o : Out) (a b : Fin 8) : ℕ :=
  if o.2.2.2.val < 5 then
    getN ((T.bits (!o.1) o.2.1 o.2.2.1).atIndex o.2.2.2.val) a b
  else T.tail

def AtFloor (v : Knot) (T : TB) : Prop :=
  ∀ (o : Out) (a b : Fin 8), physical v (T.low/100) o a b ≤ (tabulated T o a b : ℝ) / 10^8

theorem upper_physical {T : TB} {v : Knot} (good : AtFloor v T)
    (hb : 0 ≤ v.b) (ha : 0 ≤ v.a) {M : ℝ} (hm : T.low/100 ≤ M)
    (o : Out) (a b : Fin 8) :
    physical v M o a b ≤ (tabulated T o a b : ℝ) / 10^8 :=
  (physical_anti hb ha hm o a b).trans (good o a b)

def tableMean (T : TB) (d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (a b : Fin 8) :=
  ∑ o, MatrixLaw.pr d q₂ q₃ py o * ((tabulated T o a b:ℝ) / 10^8)

theorem average_upper {T : TB} {v : Knot} (good : AtFloor v T)
    (hb : 0 ≤ v.b) (ha : 0 ≤ v.a) {M : ℝ} (hm : T.low/100 ≤ M)
    {d q₂ q₃ : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) (h₃ : 0 ≤ q₃ ∧ q₃ ≤ 1)
    {py : Fin 6 → ℝ} (hpy : ∀ j, 0 ≤ py j) (a b : Fin 8) :
    average v M d q₂ q₃ py a b ≤ tableMean T d q₂ q₃ py a b := by
  refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
    (upper_physical good hb ha hm o a b) (MatrixLaw.pr_nonneg hd h₂ h₃ hpy o)

end Reservations.Exterior.CertKernel
