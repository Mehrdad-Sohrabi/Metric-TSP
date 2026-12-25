import Reservations.RegionalScalar
import Reservations.Constants

/-!
# Parameter identification for the exterior formulas
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
set_option maxHeartbeats 1150000

theorem parameters :
    Λ = 1/(2-(Column.theta:ℝ)) ∧ ρ = (Column.rho:ℝ) ∧ δ = (Column.delta:ℝ) ∧
    φ = (Column.phi:ℝ) ∧ bStar = (Column.theta:ℝ)/(1-Column.theta) ∧
    splitWeight = (Column.cQ:ℝ)/Column.cStar ∧
    pivot = ((Column.y:ℝ)+(2*Column.r0-4)/(1+Column.r0))/2 ∧
    maxX .mixed = (0.4+(Column.y:ℝ))/2 ∧ cr .mixed = (Column.C0:ℝ) ∧
    cr .first = (Column.CH:ℝ) ∧ cr .low = (Column.CH:ℝ) ∧ cr .high = (Column.CB:ℝ) := by
  norm_num [Λ,ρ,δ,φ,bStar,splitWeight,pivot,maxX,cr,Column.theta,Column.rho,
    Column.delta,Column.phi,Column.cQ,Column.cStar,Column.mu,Column.gamma,Column.J,
    Column.t,Column.p,Column.r0,Column.y,Column.C0,Column.CH,Column.CB]

theorem parameter_bounds :
    1/1.64 ≤ Λ ∧ Λ ≤ 0.62 ∧ 1/16 ≤ ρ ∧ ρ ≤ 0.073 ∧
    0 ≤ δ ∧ δ ≤ 1 ∧ 0.107 ≤ φ-1/2 ∧ φ-1/2 ≤ 0.125 ∧
    0.282 ≤ pivot ∧ pivot ≤ 0.283 ∧ 0.55 ≤ bStar ∧ bStar ≤ 1 ∧
    0 ≤ splitWeight ∧ splitWeight ≤ 1 := by
  norm_num [Λ,ρ,δ,φ,pivot,bStar,splitWeight]

theorem mixed_weight (z : ℝ) :
    ω .mixed z = ((Column.cQ:ℝ)*τ z+(Column.mu:ℝ)*(Column.gamma:ℝ)*min z (1-z))
      /(Column.cStar:ℝ) := by
  simp only [ω,ite_true]
  norm_num [splitWeight,Column.cQ,Column.cStar,Column.mu,Column.gamma,Column.J,
    Column.t,Column.p,Column.rho]
  ring

theorem third_rate_eq (e : ℝ) :
    thirdRate e = (Column.CB:ℝ)*Column.rB/
      ((Column.rB:ℝ)*((Column.CB:ℝ)/Column.CH*(2-e)+e-1)) := by
  unfold thirdRate thirdFactor
  have cb : cr .high = (Column.CB:ℝ) := by norm_num [cr,Column.CB]
  have ch : cr .low = (Column.CH:ℝ) := by norm_num [cr,Column.CH]
  rw [cb,ch,mul_comm (Column.rB:ℝ),mul_div_mul_right _ _ (by norm_num [Column.rB])]

theorem third_beta_bounds {e : ℝ} (a : 1 ≤ e) (c : e ≤ 2) :
    0.53 ≤ thirdBeta e ∧ thirdBeta e ≤ 0.69 := by
  unfold thirdBeta
  constructor <;> linarith

end Reservations.Exterior.Controls.Region
