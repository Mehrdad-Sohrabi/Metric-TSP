import Reservations.PathContacts

/-!
# Exact coefficient substitutions for eliminating the two deficits
-/
noncomputable section
namespace Reservations.Paths.Global
open Column
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def Bprime : ℝ := (chi:ℝ)*B
def bp : ℝ := Bprime/v
def bh : ℝ := (B:ℝ)/((h:ℝ)*v)
def rq : ℝ := (R:ℝ)*(1-theta)/theta
def rh : ℝ := (R:ℝ)/(2*theta)
def cs : ℝ := (Price.η:ℝ)*rho/v

theorem identity : τ = 1+T := by
  unfold τ T
  exact_mod_cast (by decide +kernel : Price.τ = 1+Price.T)

theorem coefficients : 0 ≤ bp ∧ 1+T+bh ≤ (cQ:ℝ) ∧ rq ≤ (cQ:ℝ) ∧
    1+T+wi ≤ hiRate ∧ rh ≤ hiRate := by
  rw [← identity]
  refine ⟨?_,?_,?_,le_max_left _ _,le_max_right _ _⟩
  · unfold bp Bprime
    have h := (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (0:ℚ) ≤ chi*B/v)
    push_cast at h
    exact h
  · unfold τ bh
    have h := (Rat.cast_le (K := ℝ)).mpr Price.elimination.2.1
    push_cast at h
    exact h
  · unfold rq
    have h := (Rat.cast_le (K := ℝ)).mpr Price.elimination.1
    push_cast at h
    exact h

theorem qE_eq : qE = (cQ:ℝ)-2*(1+T)-bh+R := by
  rw [← identity]
  unfold qE Price.qE τ bh
  push_cast
  rfl

theorem d_eq : (Column.d:ℝ) = (R:ℝ)+(1+T+bp)/2 := by
  unfold Column.d T Price.T bp Bprime
  push_cast
  ring

theorem wi_eq : wi = (k:ℝ)+sig := by unfold wi Price.wi; push_cast; rfl

theorem v_eq : (v:ℝ) = (zeta:ℝ)-rho := by unfold v; push_cast; rfl

theorem B_eq : (B:ℝ) = (f:ℝ)*zeta := by unfold B; push_cast; rfl

end Reservations.Paths.Global
