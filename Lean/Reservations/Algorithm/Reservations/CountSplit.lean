import Reservations.CountShape

/-!
# Reduction to a few scalar tests at one mean

Remove levels four and three by comparing the two possible endpoints
of the segment for p₃. A second comparison removes p₂. At every step
the signs are those of a linear functional on the six capped values.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {v : ℝ} {p g : Fin 6 → ℝ}

def alpha (v : ℝ) := (v-1+extra v)/2
def beta (v : ℝ) := v-1 + (v-2)*alpha v

def A (v : ℝ) (g : Fin 6 → ℝ) (d : ℝ) :=
  g 0 + v*g 1 + v^2/2*g 2 + v^3/2*d
def B (v : ℝ) (g : Fin 6 → ℝ) (d : ℝ) :=
  g 1 + alpha v*g 2 + beta v*d
def C (v : ℝ) (g : Fin 6 → ℝ) (d : ℝ) := g 2 + (v-2)*d
def A₁ (v : ℝ) (g : Fin 6 → ℝ) := (1-v)*g 0+v*g 1
def A₂ (v : ℝ) (g : Fin 6 → ℝ) := (2-v)*(g 0+v*g 1)+v^2*g 2
def B₂ (v : ℝ) (g : Fin 6 → ℝ) := (2-v)*g 1+(v-1)*g 2

structure Tests (v : ℝ) (g : Fin 6 → ℝ) : Prop where
  small : v < 1 → 0 ≤ A₁ v g
  midA : v < 2 → 0 ≤ A₂ v g
  midB : 1 ≤ v → v < 2 → 0 ≤ B₂ v g
  full : ∀ d : ℝ, d = g 3/3 + v*g 4/12 ∨ v < 3 ∧ (3-v)*d = g 3 →
    0 ≤ A v g d ∧ (1 ≤ v → 0 ≤ B v g d) ∧ (2 ≤ v → 0 ≤ C v g d)
  hi₃ : 0 ≤ g 3
  hi₄ : 0 ≤ g 4
  hi₅ : 0 ≤ g 5

theorem first_split (hp : Shape v p) {a b : ℝ} (ha : 0 ≤ a)
    (h₁ : 1 ≤ v → 0 ≤ b) (h₀ : v < 1 → 0 ≤ (1-v)*a + v^2*b) :
    0 ≤ p 0*a + (p 1 - v*p 0)*b := by
  have he := sub_nonneg.mpr hp.le₁
  rcases lt_or_ge v 1 with h|h
  · have H := add_nonneg (mul_nonneg hp.nn₁ ha) (mul_nonneg he (h₀ h))
    unfold one at H
    have H₁ := hp.nn₁
    unfold one at H₁
    by_cases hv : v = 0
    · subst v
      have he0 : p 1 - 0*p 0 = 0 := by linarith only [hp.nn 1,H₁]
      rw [he0,zero_mul,add_zero]
      exact mul_nonneg (hp.nn _) ha
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hv)
    linarith only [H]
  · exact add_nonneg (mul_nonneg (hp.nn _) ha) (mul_nonneg he (h₁ h))

theorem last_split (hp : Shape v p) (ht : Tests v g) :
    ∃ d : ℝ, (d = g 3/3 + v*g 4/12 ∨ v < 3 ∧ (3-v)*d = g 3) ∧
    two v (p 0) (p 1) (p 2)*d ≤ p 3*g 3 + p 4*g 4 := by
  have hh := hp.le₄
  unfold three at hh
  by_cases h : 0 ≤ 4*g 3+(v-3)*g 4
  · refine ⟨_,Or.inl rfl,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hh ht.hi₄,mul_le_mul_of_nonneg_right hp.le₃ h]
  · have h₀ : 0 < 3-v := by
      by_contra! hn
      exact h (add_nonneg (by linarith only [ht.hi₃]) (mul_nonneg (by linarith) ht.hi₄))
    let d := g 3 / (3-v)
    have e : (3-v)*d = g 3 := by unfold d;field_simp
    refine ⟨d,Or.inr ⟨by linarith,e⟩,?_⟩
    have hd : 0 ≤ g 4 - 4*d := by
      apply nonneg_of_mul_nonneg_right _ h₀
      linarith only [h,e]
    have h₃ := hp.nn₃
    unfold three at h₃
    linarith only [mul_nonneg h₃ hd,mul_le_mul_of_nonneg_right hh ht.hi₄,
      congrArg (fun x => p 3*x) e]

theorem second_split (hp : Shape v p) (ht : Tests v g) {d : ℝ}
    (hd : d = g 3/3 + v*g 4/12 ∨ v < 3 ∧ (3-v)*d = g 3) :
    0 ≤ p 0*g 0 + p 1*g 1 + p 2*g 2 + two v (p 0) (p 1) (p 2)*d := by
  obtain ⟨ha,hb,hc⟩ := ht.full d hd
  by_cases h : 0 ≤ C v g d
  · have h₁ := first_split hp ha hb (by
      intro h₀
      have he : extra v = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h₀.le))
      have hw := ht.small h₀
      unfold A B beta alpha
      rw [he]
      unfold A₁ at hw
      linarith only [hw])
    have h₂ := mul_le_mul_of_nonneg_right hp.le₂ h
    unfold A B beta alpha at h₁
    unfold C one at h₂
    unfold two one
    linarith only [h₁,h₂]
  · have hv : v < 2 := lt_of_not_ge (fun h' => h (hc h'))
    have h₁ := first_split hp (ht.midA hv) (fun h' => ht.midB h' hv) (by
      intro h₀
      have hw := mul_nonneg (sub_nonneg.mpr hv.le) (ht.small h₀)
      unfold A₂ B₂
      unfold A₁ at hw
      linarith only [hw])
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hp.nn₂ (le_of_not_ge h)
    unfold A₂ B₂ at h₁
    unfold C at h₂
    unfold two one at h₂ ⊢
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hv)
    linarith only [h₁,h₂]

theorem Shape.certify (hp : Shape v p) (ht : Tests v g) : 0 ≤ ∑ i, p i * g i := by
  obtain ⟨d,hd,h₀⟩ := last_split hp ht
  simp only [Fin.sum_univ_six]
  linarith only [h₀,second_split hp ht hd,mul_nonneg (hp.nn 5) ht.hi₅]

end Reservations.Exterior.CertKernel.Count
