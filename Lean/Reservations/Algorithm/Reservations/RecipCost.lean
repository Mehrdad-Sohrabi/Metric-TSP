import Reservations.MeanCharge
import Reservations.CertReduction

/-!
# Conditional cost of one capped trial count

Averaging over the three distinguished trials gives a cost in
[0, 4(1+0.70·4)]. Only the difference between that cost and the
tail cost is needed for interpolation.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Recip
open PanelChart Finset MatrixLaw
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

abbrev Side := Bool × Bool × Bool

def outcomes : (Fin 6 × Side) ≃ Out where
  toFun b := (b.2.1,b.2.2.1,b.2.2.2,b.1)
  invFun o := (o.2.2.2,o.1,o.2.1,o.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def wt (d q₂ q₃ : ℝ) (b : Side) :=
  (if b.1 then 1-d else d) * (if b.2.1 then q₂ else 1-q₂) * (if b.2.2 then q₃ else 1-q₃)

def inner (d q₂ q₃ : ℝ) (F : Out → ℝ) (y : Fin 6) :=
  ∑ b, wt d q₂ q₃ b * F (outcomes (y,b))

theorem wt_sum (d q₂ q₃ : ℝ) : ∑ b, wt d q₂ q₃ b = 1 := by
  simp only [Side,Fintype.sum_prod_type,Fintype.sum_bool,wt,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem inner_eq (d q₂ q₃ : ℝ) (F : Out → ℝ) (py : Fin 6 → ℝ) :
    ∑ o, pr d q₂ q₃ py o * F o = ∑ y, py y * inner d q₂ q₃ F y := by
  rw [← Equiv.sum_comp outcomes (fun o => pr d q₂ q₃ py o * F o),Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [inner,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  change wt d q₂ q₃ b * py y * F (outcomes (y,b)) = _
  ring

theorem inner_bound {d q₂ q₃ : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (h₂ : 0 ≤ q₂ ∧ q₂ ≤ 1)
    (h₃ : 0 ≤ q₃ ∧ q₃ ≤ 1) (F : Out → ℝ) (hF : ∀ o, 0 ≤ F o ∧ F o ≤ 0.70) (y : Fin 6) :
    0 ≤ inner d q₂ q₃ F y ∧ inner d q₂ q₃ F y ≤ 0.70 := by
  have hw (b : Side) : 0 ≤ wt d q₂ q₃ b := by
    unfold wt
    exact mul_nonneg (mul_nonneg (by split <;> linarith [hd.1,hd.2])
      (by split <;> linarith [h₂.1,h₂.2])) (by split <;> linarith [h₃.1,h₃.2])
  refine ⟨sum_nonneg fun b _ => mul_nonneg (hw b) (hF _).1,?_⟩
  calc
    _ ≤ ∑ b, wt d q₂ q₃ b * 0.70 :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hF _).2 (hw b)
    _ = 0.70 := by rw [← sum_mul,wt_sum,one_mul]

def cost (P m d q₂ q₃ : ℝ) (F : Out → ℝ) (y : Fin 6) :=
  P * ((if y = 0 then d*(1-q₂)*(1-q₃) else 0) + m*inner d q₂ q₃ F y)

theorem cost_bound {P m d q₂ q₃ : ℝ} (hP : 0 ≤ P ∧ P ≤ 4) (hm : 0 ≤ m ∧ m ≤ 4)
    (hd : 0 ≤ d ∧ d ≤ 1) (h₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) (h₃ : 0 ≤ q₃ ∧ q₃ ≤ 1)
    (F : Out → ℝ) (hF : ∀ o, 0 ≤ F o ∧ F o ≤ 0.70) (y : Fin 6) :
    0 ≤ cost P m d q₂ q₃ F y ∧ cost P m d q₂ q₃ F y ≤ 4*(1+0.70*4) := by
  have hi := inner_bound hd h₂ h₃ F hF y
  have hx : 0 ≤ d*(1-q₂)*(1-q₃) := mul_nonneg
    (mul_nonneg hd.1 (sub_nonneg.mpr h₂.2)) (sub_nonneg.mpr h₃.2)
  have hy : d*(1-q₂)*(1-q₃) ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg hd.1 (sub_nonneg.mpr h₂.2))
      (sub_le_self _ h₃.1)).trans ((mul_le_of_le_one_right hd.1 (sub_le_self _ h₂.1)).trans hd.2)
  have h₀ : 0 ≤ (if y = 0 then d*(1-q₂)*(1-q₃) else 0) := by split <;> first | exact hx | exact le_rfl
  have h₁ : (if y = 0 then d*(1-q₂)*(1-q₃) else 0) ≤ 1 := by split <;> first | exact hy | exact zero_le_one
  have h₄ := add_nonneg h₀ (mul_nonneg hm.1 hi.1)
  refine ⟨mul_nonneg hP.1 h₄,mul_le_mul hP.2 (add_le_add h₁ ?_) h₄ (by norm_num)⟩
  rw [mul_comm (0.70:ℝ)]
  exact mul_le_mul hm.2 hi.2 hi.1 (by norm_num)

theorem cost_eq (v : Knot) (M P m d q₂ q₃ : ℝ) (py : Fin 6 → ℝ)
    (z : Fin 8 → ℝ) (hz1 : ∑ i,z i = 1) :
    physicalTest v M P m d q₂ q₃ py z =
    P - m*priceAt v P -
      ∑ y, py y * cost P m d q₂ q₃ (fun o => bilinear z (physical v M o)) y := by
  rw [physicalTest,hz1,one_pow,mul_one,average_eq,inner_eq]
  let F := fun o => bilinear z (physical v M o)
  have hr : (∑ y, py y * cost P m d q₂ q₃ F y) =
      P*(py 0*(d*(1-q₂)*(1-q₃)))+P*m*(∑ y, py y * inner d q₂ q₃ F y) := by
    have h (y : Fin 6) : py y * cost P m d q₂ q₃ F y =
        P*(if y = 0 then py 0*(d*(1-q₂)*(1-q₃)) else 0) +
        P*m*(py y * inner d q₂ q₃ F y) := by
      unfold cost
      split <;> first | subst y; ring | ring
    simp_rw [h]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    simp
  rw [hr]
  ring

end Reservations.Exterior.CertKernel.Recip
