import Reservations.CertPhysical

/-! ## Charges and upper tables for the mixed estimate in §5.4 -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset PanelChart MatrixLaw
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def decodeM (s : Spec) : Knot :=
  ⟨s.bN/(s.bD:ℝ),s.rN/(s.rD:ℝ),s.WN/(s.WD:ℝ),s.capN/(s.capD:ℝ),
   0.516 - s.betaN/(s.betaD:ℝ),s.ramp⟩

def charged (v : Knot) (M : ℝ) (o : Out) (i j : Fin 8) : ℝ :=
  v.b * MatrixLaw.chg (if v.ramp then 0 else v.r) 0.275 (1/20) M v.a o i j +
    (MatrixLaw.len v.r o i + MatrixLaw.len v.r o j)/2

def physical (v : Knot) (M : ℝ) (o : Out) := transformed (charged v M o)

theorem physical_eq (v : Knot) (M : ℝ) (o : Out) (z : Fin 8 → ℝ) :
    let r := if v.ramp then 0 else v.r
    bilinear z (physical v M o) =
      form v.b r 0.275 (1/20) M v.a o z +
      form 0 v.r 0.275 (1/20) M v.a o z - form 0 r 0.275 (1/20) M v.a o z := by
  intro r
  rw [physical,transform_eq]
  unfold form
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold charged ent r
  ring

def average (v : Knot) (M d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (a b : Fin 8) : ℝ :=
  ∑ o, pr d q₂ q₃ py o * physical v M o a b

theorem average_eq (v : Knot) (M d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (z : Fin 8 → ℝ) :
    bilinear z (average v M d q₂ q₃ py) =
      ∑ o, pr d q₂ q₃ py o * bilinear z (physical v M o) := by
  unfold average bilinear
  simp only [mul_sum]
  have swap (a : Fin 8) :
      (∑ b, ∑ o, z a * z b * (pr d q₂ q₃ py o * physical v M o a b)) =
      (∑ o, ∑ b, z a * z b * (pr d q₂ q₃ py o * physical v M o a b)) := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  exact sum_congr rfl (fun o _ => sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by ring)))

theorem unified_test (v : Knot) (P H M d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (z : Fin 8 → ℝ) :
    (P * (1 - d*(1-q₂)*(1-q₃)*py 0) - M*H) * (∑ i,z i)^2 -
       P*M*bilinear z (average v M d q₂ q₃ py) =
      if v.ramp then BInterp.testW P H d q₂ q₃ py v.b v.r 0.275 (1/20) M v.a z
      else BinomialLaw.test P H d q₂ q₃ py v.b v.r 0.275 (1/20) M v.a z := by
  have h : bilinear z (average v M d q₂ q₃ py) =
      qf d q₂ q₃ py v.b (if v.ramp then 0 else v.r) 0.275 (1/20) M v.a z +
      qf d q₂ q₃ py 0 v.r 0.275 (1/20) M v.a z -
      qf d q₂ q₃ py 0 (if v.ramp then 0 else v.r) 0.275 (1/20) M v.a z := by
    rw [average_eq]
    simp only [physical_eq, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, qf]
  rw [h]
  cases v.ramp
  · simp [BinomialLaw.test]
  · simp only [BInterp.testW,MatrixLaw.qf_split,ite_true]
    ring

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

def AtFloor (v : Knot) (T : TB) : Prop :=
  ∀ (o : Out) (a b : Fin 8), physical v (T.low/100) o a b ≤ (tabulated T o a b : ℝ) / 10^8

theorem upper_physical {T : TB} {v : Knot} (good : AtFloor v T)
    (hb : 0 ≤ v.b) (ha : 0 ≤ v.a) {M : ℝ} (hm : T.low/100 ≤ M)
    (o : Out) (a b : Fin 8) :
    physical v M o a b ≤ (tabulated T o a b : ℝ) / 10^8 :=
  (physical_anti hb ha hm o a b).trans (good o a b)

theorem average_upper {T : TB} {v : Knot} (good : AtFloor v T)
    (hb : 0 ≤ v.b) (ha : 0 ≤ v.a) {M : ℝ} (hm : T.low/100 ≤ M)
    {d q₂ q₃ : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) (h₃ : 0 ≤ q₃ ∧ q₃ ≤ 1)
    {py : Fin 6 → ℝ} (hpy : ∀ j, 0 ≤ py j) (a b : Fin 8) :
    average v M d q₂ q₃ py a b ≤ tableMean T d q₂ q₃ py a b := by
  refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
    (upper_physical good hb ha hm o a b) (MatrixLaw.pr_nonneg hd h₂ h₃ hpy o)

end Reservations.Exterior.CertKernel.Mixed
