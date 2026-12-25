import Reservations.MixedScalar
import Reservations.MeanComplete
import Reservations.RecipCost

/-! ## The mixed grid and its interpolation target -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset PanelChart

def priceAt (v : Knot) (_P : ℝ) := price 0.516 v.b v.r v.w v.bonus

def physicalTest (v : Knot) (M P m d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (z : Fin 8 → ℝ) :=
  (P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P) * (∑ i,z i)^2 -
    P*m*bilinear z (average v M d q₂ q₃ py)

structure Sample (k s : ℕ) (M d q₂ q₃ : ℝ) : Prop where
  dense : 0.8 ≤ M
  close : |meshMean k s d q₂ q₃ - M| ≤ 0.01
  hd : 0 ≤ d ∧ d ≤ 1
  h₃ : 0 ≤ q₃
  h₃₂ : q₃ ≤ q₂
  h₂ : q₂ ≤ 1
  pressure : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 2.4

def sampleTest (v : Knot) (k s : ℕ) (M d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) (py : Fin 6 → ℝ) :=
  physicalTest v M (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃) d q₂ q₃ py z

def Grid (v : Knot) : Prop :=
  ∀ (k m s : ℕ) (M d q₂ q₃ : ℝ), Sample k s M d q₂ q₃ → s ≤ 100*m →
  ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) → ∑ i,z i = 1 →
  ∀ y : ℝ, 0 ≤ y ∧ y ≤ 1 →
    0.001 ≤ sampleTest v k s M d q₂ q₃ z (BinomialLaw.binLaw k m (trialRate m y s))

def payoff (v : Knot) (M P m d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) (j : Fin 6) :=
  P - m*priceAt v P - 0.001 -
    Recip.cost P m d q₂ q₃ (fun o => bilinear z (physical v M o)) j

open Recip (cost inner inner_eq)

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

theorem sum_eq (v : Knot) (M P m d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) (hz1 : ∑ i,z i = 1)
    (p : Fin 6 → ℝ) (hp : ∑ j,p j = 1) :
    ∑ j, p j*payoff v M P m d q₂ q₃ z j = physicalTest v M P m d q₂ q₃ p z - 0.001 := by
  rw [cost_eq _ _ _ _ _ _ _ _ _ hz1]
  simp only [payoff,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
  ring

end Reservations.Exterior.CertKernel.Mixed
