import Reservations.CountRecurrence

/-!
# A six-point outer approximation to the family of trial laws

The extra inequality at count two follows from the shift identity
for T when k = 0 and from its first-moment interpretation when k > 0.
All inequalities are linear in the law at a fixed mean.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open Finset BinomialLaw
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def extra (v : ℝ) := max 0 (min 1 (v-1))

def one (v p₀ p₁ : ℝ) := v*p₀ + (v-1)*p₁
def two (v p₀ p₁ p₂ : ℝ) := one v p₀ p₁ + (v-2)*p₂
def three (v p₀ p₁ p₂ p₃ : ℝ) := two v p₀ p₁ p₂ + (v-3)*p₃

structure Shape (v : ℝ) (p : Fin 6 → ℝ) : Prop where
  nn : ∀ j, 0 ≤ p j
  sum : ∑ j, p j = 1
  le₁ : v*p 0 ≤ p 1
  nn₁ : 0 ≤ one v (p 0) (p 1)
  le₂ : one v (p 0) (p 1) + extra v*(p 1-v*p 0) ≤ 2*p 2
  nn₂ : 0 ≤ two v (p 0) (p 1) (p 2)
  le₃ : two v (p 0) (p 1) (p 2) ≤ 3*p 3
  nn₃ : 0 ≤ three v (p 0) (p 1) (p 2) (p 3)
  le₄ : three v (p 0) (p 1) (p 2) (p 3) ≤ 4*p 4

theorem strengthened (k m : ℕ) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1)
    {v : ℝ} (hv : v = k+m*y) :
    moment v (point k m y) 2 + extra v * (point k m y 1 - v*point k m y 0)
      ≤ 2*point k m y 2 := by
  let p := point k m y
  have hp := point_nn k m hy
  change moment v p 2 + extra v * (p 1-v*p 0) ≤ 2*p 2
  have e (i : ℕ) : moment v p i = (i-(k:ℝ))*(1-y)*p i := by
    rw [hv];exact moment_eq k m y i
  have h₁ : moment v p 1 = v*p 0 := by simp [moment]
  have h₂ : moment v p 2 = v*p 0 + (v-1)*p 1 := by
    rw [moment_step,h₁,Nat.cast_one]
  have hnn : 0 ≤ v := by rw [hv];have := hy.1;positivity
  have he : moment v p 2 ≤ 2*p 2 := by
    rw [hv];simpa only [Nat.cast_ofNat] using (moment_range k m hy 2).2
  by_cases h : v ≤ 1
  · rw [extra,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h)),zero_mul,add_zero]
    exact he
  rw [extra,max_eq_right (le_min zero_le_one (sub_nonneg.mpr (lt_of_not_ge h).le))]
  have hm : min 1 (v-1)*p 1 ≤ moment v p 2 := by
    have h₃ := mul_le_mul_of_nonneg_right (min_le_right 1 (v-1)) (hp 1)
    rw [h₂]
    exact h₃.trans (le_add_of_nonneg_left (mul_nonneg hnn (hp 0)))
  have e₁ := e 1
  have e₂ := e 2
  norm_num at e₁ e₂
  by_cases hk : k = 0
  · rw [hk,Nat.cast_zero] at e₁ e₂
    have hs : p 1 - v*p 0 = y*p 1 := by linarith only [e₁,h₁]
    rw [hs]
    linarith only [e₂,mul_le_mul_of_nonneg_left (hm.trans he) hy.1]
  · have hz : p 0 = 0 := by simp [p,point,hk]
    rw [hz,mul_zero,sub_zero]
    have hl : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have ha : (2-(k:ℝ))*(1-y) ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith : 2-(k:ℝ) ≤ 1)
        (sub_nonneg.mpr hy.2),hy.1]
    linarith only [e₂,mul_le_mul_of_nonneg_right ha (show 0 ≤ p 2 from hp 2),hm]

theorem shape (k m : ℕ) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) :
    Shape (k+m*y) (binLaw k m y) := by
  have hnn (i : Fin 6) : 0 ≤ binLaw k m y i := by
    have := hy.1
    have h := sub_nonneg.mpr hy.2
    unfold binLaw binExp
    exact sum_nonneg fun j _ => mul_nonneg (by dsimp only;split <;> norm_num) (by positivity)
  refine ⟨hnn,binLaw_sum k m y,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    have h₁ := (moment_range k m hy 1).2
    have h₂ := (moment_range k m hy 2).1
    have h₃ := moment_range k m hy 3
    have h₄ := moment_range k m hy 4
    have h := strengthened k m hy rfl
    norm_num [moment,sum_range_succ] at h₁ h₂ h₃ h₄ h
    simp only [one,two,three,cap_low y (0:Fin 6) (by decide),cap_low y (1:Fin 6) (by decide),
      cap_low y (2:Fin 6) (by decide),cap_low y (3:Fin 6) (by decide),
      cap_low y (4:Fin 6) (by decide)]
    first | exact h₁ | exact h₂ | exact h | exact h₃.1 | exact h₃.2 | exact h₄.1 | exact h₄.2

end Reservations.Exterior.CertKernel.Count
