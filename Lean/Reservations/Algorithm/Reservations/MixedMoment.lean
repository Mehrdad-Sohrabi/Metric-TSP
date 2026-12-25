import Reservations.CountRays

/-!
# A sharper upper bound on the fifth truncated moment

The last capped atom stands for the whole tail, and includes both points 5 and 6.
The constraints at these two points yield a stronger inequality on that atom.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset BinomialLaw Reservations.Exterior.CertKernel.Count
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

theorem point_sum (k m i : ℕ) (y : ℝ) :
    point k m y i =
    ∑ j ∈ range (m+1), (if k+j=i then (1:ℝ) else 0) * finitePoint m y j := by
  by_cases hi : k ≤ i
  · have he (j : ℕ) : k+j=i ↔ j=i-k := by omega
    by_cases ht : i-k ∈ range (m+1)
    · simp [point,hi,he,ite_mul,ht]
    · have h₀ : m < i-k := by rw [mem_range] at ht;omega
      simp [point,hi,he,ite_mul,ht,finitePoint,Nat.choose_eq_zero_of_lt h₀]
  · have he (j : ℕ) : k+j≠i := by omega
    simp [point,hi,he]

theorem cap_high (k m : ℕ) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) :
    point k m y 5 + point k m y 6 ≤ binLaw k m y 5 := by
  rw [point_sum,point_sum,← sum_add_distrib]
  change _ ≤ ∑ j ∈ range (m+1), (if cap (k+j) = 5 then (1:ℝ) else 0)*finitePoint m y j
  refine sum_le_sum fun j _ => ?_
  rw [← add_mul]
  have h₁ := hy.1
  have h₂ := sub_nonneg.mpr hy.2
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ finitePoint m y j by unfold finitePoint;positivity)
  have he : cap (k+j)=5 ↔ 5 ≤ k+j := by
    rw [Fin.ext_iff]
    change min (k+j) 5 = 5 ↔ _
    omega
  simp only [he]
  split_ifs <;> norm_num <;> omega

def fourth (v : ℝ) (p : Fin 6 → ℝ) := three v (p 0) (p 1) (p 2) (p 3)
def fifth (v : ℝ) (p : Fin 6 → ℝ) := fourth v p + (v-4)*p 4

theorem strong_bound (k m : ℕ) {y v : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hv : (k:ℝ)+m*y=v) :
    0 ≤ fifth v (binLaw k m y) ∧ (6+v)*fifth v (binLaw k m y) ≤ 30*binLaw k m y 5 := by
  subst v
  have h₅ := moment_range k m hy 5
  have h₆ := (moment_range k m hy 6).2
  have h₀ := cap_high k m hy
  have hn := hy.1
  have ha := mul_le_mul_of_nonneg_left h₅.2 (show 0 ≤ 1+(k:ℝ)+m*y by positivity)
  norm_num [moment,sum_range_succ] at h₅ h₆ ha
  simp only [fifth,fourth,one,two,three,cap_low y (0:Fin 6) (by decide),
    cap_low y (1:Fin 6) (by decide),cap_low y (2:Fin 6) (by decide),
    cap_low y (3:Fin 6) (by decide),cap_low y (4:Fin 6) (by decide)]
  exact ⟨h₅.1,by linarith! only [h₆,h₀,ha]⟩

def smooth (v : ℝ) (g : Fin 6 → ℝ) (j : Fin 6) :=
  if j = 4 then min (4*g 4/(4-v)) (g 4 + v*(6+v)/30*g 5) else if j = 5 then 0 else g j

theorem fourth_le {v : ℝ} {p g : Fin 6 → ℝ} (hp : Shape v p) (hv : 0 ≤ v) (hv' : v < 4)
    (hg : 0 ≤ g 5) (h₅ : 0 ≤ fifth v p ∧ (6+v)*fifth v p ≤ 30*p 5) :
    fourth v p * smooth v g 4 ≤ 4*(p 4*g 4 + p 5*g 5) := by
  have h₄ : fourth v p ≤ 4*p 4 := hp.le₄
  have ha : (4-v)*smooth v g 4 ≤ 4*g 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr hv')).mp (by simp [smooth])
  have hb : smooth v g 4 ≤ g 4 + v*(6+v)/30*g 5 := by simp [smooth]
  rcases hv.eq_or_lt with he|he
  · subst v
    norm_num at hb
    have hf := h₅.1
    unfold fifth at hf
    have hz : fourth 0 p = 4*p 4 := by linarith only [hf,h₄]
    rw [hz]
    linarith only [mul_le_mul_of_nonneg_left hb (hp.nn 4),mul_nonneg (hp.nn 5) hg]
  have hh := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h₄)
  have hi := mul_le_mul_of_nonneg_left hb h₅.1
  have hj := mul_le_mul_of_nonneg_right h₅.2 (mul_nonneg he.le hg)
  unfold fifth at hi hj
  apply (mul_le_mul_iff_right₀ he).mp
  linarith only [hh,hi,hj]

end Reservations.Exterior.CertKernel.Mixed
