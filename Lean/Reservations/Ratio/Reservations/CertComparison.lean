import Reservations.CertCoordinates

/-!
# Monotonicity of the pointwise test

Upper bounds on the price, the probability of no residual successes and
each entry of the charge matrix all give lower bounds on the full test.
-/

namespace Reservations.Exterior.CertKernel

theorem boxEntry_anti {P M d q₂ q₃ H H' A A' : ℝ} {E E' : Bool → Bool → Bool → ℝ}
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hd : 0 ≤ d ∧ d ≤ 1)
    (h₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) (h₃ : 0 ≤ q₃ ∧ q₃ ≤ 1)
    (hH : H ≤ H') (hA : A ≤ A') (hE : ∀ i j k, E i j k ≤ E' i j k) :
    boxEntry P M d q₂ q₃ H' A' E' ≤ boxEntry P M d q₂ q₃ H A E := by
  have hd₀ := hd.1
  have hd₁ := sub_nonneg.mpr hd.2
  have h₂₀ := h₂.1
  have h₂₁ := sub_nonneg.mpr h₂.2
  have h₃₀ := h₃.1
  have h₃₁ := sub_nonneg.mpr h₃.2
  have h₀ : 0 ≤ d * (1-q₂) * (1-q₃) := mul_nonneg (mul_nonneg hd₀ h₂₁) h₃₁
  have hh (i : Bool) :
      (1-q₂)*(1-q₃)*E i false false + (1-q₂)*q₃*E i false true +
        q₂*(1-q₃)*E i true false + q₂*q₃*E i true true ≤
      (1-q₂)*(1-q₃)*E' i false false + (1-q₂)*q₃*E' i false true +
        q₂*(1-q₃)*E' i true false + q₂*q₃*E' i true true :=
    add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hE i false false) (mul_nonneg h₂₁ h₃₁))
      (mul_le_mul_of_nonneg_left (hE i false true) (mul_nonneg h₂₁ h₃₀)))
      (mul_le_mul_of_nonneg_left (hE i true false) (mul_nonneg h₂₀ h₃₁)))
      (mul_le_mul_of_nonneg_left (hE i true true) (mul_nonneg h₂₀ h₃₀))
  exact sub_le_sub (sub_le_sub
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hA h₀) 1) hP)
      (mul_le_mul_of_nonneg_left hH hM))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hh false) hd₁)
      (mul_le_mul_of_nonneg_left (hh true) hd₀)) (mul_nonneg hP hM))

theorem sum_entry_anti {P M d q₂ q₃ H H' A A' : ℝ}
    {E E' : Fin 8 → Fin 8 → Bool → Bool → Bool → ℝ}
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hd : 0 ≤ d ∧ d ≤ 1)
    (h₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) (h₃ : 0 ≤ q₃ ∧ q₃ ≤ 1)
    (hH : H ≤ H') (hA : A ≤ A') (hE : ∀ a b i j k, E a b i j k ≤ E' a b i j k)
    (z : Fin 8 → ℝ) (hz : ∀ a, 0 ≤ z a) :
    (∑ a, ∑ b, z a * z b * boxEntry P M d q₂ q₃ H' A' (E' a b)) ≤
      (∑ a, ∑ b, z a * z b * boxEntry P M d q₂ q₃ H A (E a b)) := by
  refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
  exact mul_le_mul_of_nonneg_left (boxEntry_anti hP hM hd h₂ h₃ hH hA (hE a b))
    (mul_nonneg (hz a) (hz b))

end Reservations.Exterior.CertKernel
