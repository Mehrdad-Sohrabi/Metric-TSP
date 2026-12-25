import Reservations.Paths

/-! # The marginal price of contracting a dense set in §6

We use inverse density, hence even a rank-zero set has a finite parameter.
The two nonconstant branches are bounded by completing the square. -/
noncomputable section
namespace Reservations.Paths.Density
open Column Price
set_option maxHeartbeats 2000000

def weight (t : ℝ) :=
  min ((f:ℝ)/(1-f)) (min ((1+(qE:ℝ)-t)/3) ((1+2*(qE:ℝ)-t)/4))

theorem decreasing : Antitone weight := by
  intro x y h
  unfold weight
  exact min_le_min le_rfl (min_le_min (by linarith) (by linarith))

theorem base_bound (t : ℝ) : weight t ≤ (w₀:ℝ) := by
  exact (min_le_left _ _).trans (by exact_mod_cast densities.1)

theorem weight_nn {t : ℝ} (ht : t ≤ 1) : 0 ≤ weight t := by
  have hf : 0 ≤ (f:ℝ)/(1-f) := by exact_mod_cast (by decide +kernel : 0 ≤ f/(1-f))
  have hq : 0 ≤ (qE:ℝ) := by exact_mod_cast elimination.2.2.1
  exact le_min hf (le_min (by linarith) (by linarith))

private theorem quad (d b t : ℝ) (ht : 0 ≤ t) (h : max 0 d ^ 2 ≤ 4*b) :
    d*t - b - t^2 ≤ 0 := by
  have u := mul_le_mul_of_nonneg_right (le_max_right 0 d) ht
  linarith only [u,h,sq_nonneg (max 0 d - 2*t)]

private theorem comparison {t c : ℝ} (ht : 0 ≤ t)
    (ha : 2*(ae:ℝ)/3*t ≤ c*t)
    (h₁ : ((D₁:ℝ)-3*c/2)*t-B₁-t^2 ≤ 0) :
    2*(f:ℝ)*(1-t) - weight t * (2*(1-(f:ℝ))-2*t) ≤ c*t := by
  have h₂ : ((D₂:ℝ)-4*ae/3)*t-B₂-t^2 ≤ 0 :=
    quad _ _ _ ht (by have a := (Rat.cast_le (K:=ℝ)).mpr densities.2.2.2.2.1; rw [sq] at a ⊢; push_cast at a; exact a)
  unfold weight
  rcases min_choice ((f:ℝ)/(1-f)) (min ((1+(qE:ℝ)-t)/3) ((1+2*(qE:ℝ)-t)/4)) with h|h
  · rw [h]
    have hn : 1-(f:ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : 1-f ≠ 0)
    have h₃ : 2*(f:ℝ)*f/(1-f) ≤ 2*(ae:ℝ)/3 := by exact_mod_cast densities.2.1
    calc
      _ = 2*(f:ℝ)*f/(1-f)*t := by field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h₃ ht,ha]
  rw [h]
  rcases min_choice ((1+(qE:ℝ)-t)/3) ((1+2*(qE:ℝ)-t)/4) with e|e
  · rw [e]
    unfold D₁ B₁ at h₁
    push_cast at h₁
    linarith only [h₁]
  rw [e]
  unfold D₂ B₂ at h₂
  push_cast at h₂
  linarith only [h₂,ha]

theorem step {t : ℝ} (ht : 0 ≤ t) :
    2*(f:ℝ)*(1-t) - weight t * (2*(1-(f:ℝ))-2*t) ≤ 3*(ae:ℝ)/4*t := by
  have ha : 0 ≤ (ae:ℝ)*t := mul_nonneg
    (by exact_mod_cast (by decide +kernel : 0 ≤ ae)) ht
  have h₁ : ((D₁:ℝ)-9*ae/8)*t-B₁-t^2 ≤ 0 :=
    quad _ _ _ ht (by have a := (Rat.cast_le (K:=ℝ)).mpr densities.2.2.2.1; rw [sq] at a ⊢; push_cast at a; exact a)
  exact comparison ht (by linarith only [ha]) (by linarith only [h₁])

theorem short_step {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2/3) :
    2*(f:ℝ)*(1-t) - weight t * (2*(1-(f:ℝ))-2*t) ≤ 2*(ae:ℝ)/3*t := by
  have hB : 4/9 ≤ (B₁:ℝ) := by have a := (Rat.cast_le (K:=ℝ)).mpr densities.2.2.1; push_cast at a; exact a
  have hD : 2/3*((D₁:ℝ)-3*B₁/2-2/3) ≤ 2*(ae:ℝ)/3 := by
    have a := (Rat.cast_le (K:=ℝ)).mpr densities.2.2.2.2.2; push_cast at a; exact a
  refine comparison ht le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_right hD ht, sq_nonneg (2/3-t),
    mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hu)]

theorem incidence {t M X D : ℝ} (ht : t ≤ 1) (hm : 0 ≤ M)
    (hd : (X = M ∧ D ≤ 3*M) ∨ (X ≤ 2*M ∧ D ≤ 2*X)) (hx : 0 ≤ X) :
    weight t * D ≤ (qE:ℝ)*X + (1-t)*M := by
  have w := weight_nn ht
  rcases hd with ⟨rfl,h⟩|⟨h₁,h₂⟩
  · have hw : weight t ≤ (1+(qE:ℝ)-t)/3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_left h w,mul_le_mul_of_nonneg_right hw hm]
  have hw : weight t ≤ (1+2*(qE:ℝ)-t)/4 := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left h₂ w,mul_le_mul_of_nonneg_right hw hx,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht)]

end Reservations.Paths.Density
