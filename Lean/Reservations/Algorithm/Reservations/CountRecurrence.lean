import Reservations.CertDistribution

/-!
# Eliminating the trial count at every mean

For Y = k + Bin(m,y), v = k + my and pᵢ = Pr[Y = i], the truncated
moment Tᵢ = Σ_{j < i} (v−j)pⱼ equals (i−k)(1−y)pᵢ. In particular
0 ≤ Tᵢ ≤ i pᵢ. A further inequality at i = 2 will let us test a
small collection of explicit laws independent of k and m.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open Finset BinomialLaw
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

def point (k m : ℕ) (y : ℝ) (i : ℕ) :=
  if k ≤ i then finitePoint m y (i-k) else 0

def moment (v : ℝ) (p : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, (v-j)*p j

theorem point_nn (k m : ℕ) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (i : ℕ) :
    0 ≤ point k m y i := by
  have h₀ := hy.1
  have h₁ := sub_nonneg.mpr hy.2
  unfold point finitePoint
  split <;> positivity

theorem finite_step (m i : ℕ) (y : ℝ) :
    (i+1:ℝ)*(1-y)*finitePoint m y (i+1) = ((m:ℝ)-i)*y*finitePoint m y i := by
  rcases lt_or_ge i m with h|h
  · have hc : (m.choose (i+1):ℝ)*(i+1) = (m.choose i:ℝ)*(m-i) := by
      have h' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m i)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_add,Nat.cast_one] at h'
      exact h'
    unfold finitePoint
    rw [show m-i = m-(i+1)+1 by omega,pow_succ (1-y),pow_succ y]
    calc
      _ = (m.choose (i+1):ℝ)*(i+1) * (y^i*y*(1-y)^(m-(i+1))*(1-y)) := by ring
      _ = _ := by rw [hc];ring
  · have hn := Nat.choose_eq_zero_of_lt (show m < i+1 by omega)
    rcases h.eq_or_lt with he|he
    · subst i; simp [finitePoint]
    · simp [finitePoint,hn,Nat.choose_eq_zero_of_lt he]

theorem moment_step (v : ℝ) (p : ℕ → ℝ) (i : ℕ) :
    moment v p (i+1) = moment v p i + (v-i)*p i := sum_range_succ _ _

theorem moment_eq (k m : ℕ) (y : ℝ) (i : ℕ) :
    moment (k+m*y) (point k m y) i = (i-(k:ℝ))*(1-y)*point k m y i := by
  induction i with
  | zero =>
    rw [moment,sum_range_zero]
    by_cases hk : k = 0
    · simp [hk]
    · simp [point,hk]
  | succ i ih =>
    rw [moment_step,ih,Nat.cast_succ]
    by_cases hi : k ≤ i
    · rw [point,ite_eq_left hi,point,ite_eq_left (by omega : k ≤ i+1),
        show i+1-k = i-k+1 by omega]
      have h := finite_step m (i-k) y
      rw [Nat.cast_sub hi] at h
      linarith only [h]
    · rw [point,ite_eq_right hi]
      by_cases h : k = i+1
      · subst k; simp
      · rw [point,ite_eq_right (by omega : ¬k ≤ i+1)]
        ring

theorem moment_range (k m : ℕ) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (i : ℕ) :
    0 ≤ moment (k+m*y) (point k m y) i ∧
    moment (k+m*y) (point k m y) i ≤ i*point k m y i := by
  rw [moment_eq]
  by_cases h : k ≤ i
  · have hi : (k:ℝ) ≤ i := by exact_mod_cast h
    have hp := point_nn k m hy i
    exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hy.2)) hp,
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sub_nonneg.mpr hi)
      (sub_le_self _ hy.1)).trans (sub_le_self _ (Nat.cast_nonneg _))) hp⟩
  · simp [point,h]

theorem cap_low {k m : ℕ} (y : ℝ) (a : Fin 6) (ha : a.val ≤ 4) :
    binLaw k m y a = point k m y a.val := by
  rw [← finite_capped,capped]
  have he : a ≠ 5 := by
    intro e
    subst a
    exact (by decide : ¬(5:Fin 6).val ≤ 4) ha
  have hh (i : ℕ) : a = cap (k+i) ↔ k+i = a.val := by
    rw [Fin.ext_iff]
    change a.val = min (k+i) 5 ↔ k+i = a.val
    omega
  simp only [ite_eq_right he,mul_zero,zero_add,hh,mul_ite,mul_one]
  by_cases h : k ≤ a.val
  · have hu (i : ℕ) : k+i = a.val ↔ i = a.val-k := by omega
    have hx : a.val-k ∈ range (5-k) := mem_range.mpr (by omega)
    simp [point,h,hu,hx]
  · have hu (i : ℕ) : k+i ≠ a.val := by omega
    simp [point,h,hu]

end Reservations.Exterior.CertKernel.Count
