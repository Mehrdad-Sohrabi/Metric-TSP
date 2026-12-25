import Reservations.HitTour

/-!
# Integrating the thinned singleton bound

At height h each child belongs to the sublist exactly when h is at
most its first score. Its removal probability changes at the second
score. Summing the two intervals gives the child payment used in the
regional comparison.
-/
noncomputable section
namespace Reservations.Exterior.Exchange.Potential
open Finset TSPGap Single
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ} {P : Shore n} {R K : Finset (Shore n)}
    {Ω : Type} [Fintype Ω] (v : Potential n)

def exactHeight (P : Shore n) (y : ℝ) :=
  (∑ t ∈ v.heights P, if t ≤ y then v.width P t else 0) = y

theorem exact_positive (P) (y) (_hy : 0 ≤ y) (hm : y ∈ v.heights P ∨ y = 0)
    (exact : ∀ z ∈ v.heights P, v.exactHeight P z) : v.exactHeight P y := by
  rcases hm with h|rfl
  · exact exact _ h
  · exact sum_eq_zero fun t ht => ite_eq_right (not_le_of_gt (v.positive _ t ht))

theorem canonical_exact (C : Shore n → Finset (Shore n)) (A B : Shore n → Shore n → ℝ)
    (r : Shore n → Shore n → Shore n → ℝ)
    (hprob : ∀ Q U P, 0 ≤ r Q U P ∧ r Q U P ≤ 1)
    (ha : ∀ Q U P, ¬ Q ⊂ P → r Q U P = 0) {y : ℝ}
    (hy : 0 ≤ y) (hm : y ∈ (C P).image (A P) ∪ (C P).image (B P)) :
    (canonical C A B r hprob ha).exactHeight P y := by
  refine exact_positive _ _ _ hy ?_ ?_
  · rcases hy.eq_or_lt with h|h
    · exact .inr h.symm
    · exact .inl (mem_filter.mpr ⟨hm,h⟩)
  · exact (widths_exist _ (levels_positive C A B P)).choose_spec.2

theorem tail_prob (R : Finset (Shore n)) (P U : Shore n) (t : ℝ) :
    0 ≤ v.removal R P t U ∧ v.removal R P t U ≤ 1 := by
  have hr := v.prob P U
  have hno := Trial.none_nonneg (D := R) (fun i => (hr i).2)
  have hon := Trial.once_nonneg (D := R) hr
  refine ⟨Trial.nonneg hr (by split <;> decide),?_⟩
  unfold removal Trial.tail
  split_ifs <;> linarith

def paid (R : Finset (Shore n)) (P U : Shore n) (s k t : ℝ) :=
  (v.A P U - v.B P U) * payment (s-1/1000000) k t (Trial.tail R (v.rate P U) 1)
  + v.B P U * payment (s-1/1000000) k t (Trial.tail R (v.rate P U) 2)

theorem sum_paid {U : Shore n} (R : Finset (Shore n))
    (a : v.exactHeight P (v.A P U)) (b : v.exactHeight P (v.B P U))
    (ord : v.B P U ≤ v.A P U) (s k t m : ℝ) :
    m * v.paid R P U s k t =
      ∑ h ∈ v.heights P, if h ≤ v.A P U then
        v.width P h * (m * payment (s-1/1000000) k t (v.removal R P h U)) else 0 := by
  let X := payment (s-1/1000000) k t (Trial.tail R (v.rate P U) 1)
  let Y := payment (s-1/1000000) k t (Trial.tail R (v.rate P U) 2)
  have step (h) :
      (if h ≤ v.A P U then v.width P h *
        (m * payment (s-1/1000000) k t (v.removal R P h U)) else 0) =
      (if h ≤ v.A P U then v.width P h else 0) * (m*X) +
      (if h ≤ v.B P U then v.width P h else 0) * (m*(Y-X)) := by
    by_cases hb : h ≤ v.B P U
    · simp [removal,X,Y,hb,hb.trans ord]; ring
    · by_cases ha : h ≤ v.A P U <;> simp [removal,X,hb,ha]
  unfold exactHeight at a b
  simp_rw [step]
  rw [sum_add_distrib,← sum_mul,← sum_mul,a,b]
  unfold paid X Y
  ring

theorem thinned (P : Shore n) (R K : Finset (Shore n)) (q : Law Ω)
    (p : ℝ) (hp : 0 ≤ p) (N : Ω → Shore n → ℕ) (all : Ω → ℕ)
    (m s k t : Shore n → ℝ)
    (ht : ∀ i ∈ K, 0 ≤ t i ∧ t i ≤ 1)
    (bound : Endpoints q p K N m s k t)
    (tail : ∀ i ∈ K, p * q.avg (fun w => if 21 < all w then (N w i : ℝ) else 0) ≤
      m i / 1000000)
    (sizes : ∀ U ∈ K, v.exactHeight P (v.A P U) ∧ v.exactHeight P (v.B P U) ∧
      v.B P U ≤ v.A P U) :
    (∑ U ∈ K, m U * v.paid R P U (s U) (k U) (t U)) ≤
      p * q.avg (fun w => if 21 < all w then 0 else v.integrated R P K (N w)) := by
  let part := fun h => K.filter fun U => h ≤ v.A P U
  let score := fun h w => if 21 < all w then 0 else hit (part h) (N w) (v.removal R P h)
  let coeff := fun h U => m U * payment (s U-1/1000000) (k U) (t U) (v.removal R P h U)
  have layer_bound (h) : (∑ U ∈ part h, coeff h U) ≤ p * q.avg (score h) := by
    have sub : part h ⊆ K := filter_subset _ _
    exact cutoff q p hp (part h) N all m s k t (fun U hu => ht U (sub hu))
      (fun A ha => bound A (ha.trans sub)) (fun U hu => tail U (sub hu))
      _ (fun U _ => v.tail_prob R P U h)
  have ie (w) : (if 21 < all w then 0 else v.integrated R P K (N w)) =
      ∑ h ∈ v.heights P, v.width P h * score h w := by
    by_cases h : 21 < all w
    · simp [h,score]
    · simp [h,integrated,score,part]
  have lhs : (∑ U ∈ K, m U * v.paid R P U (s U) (k U) (t U)) =
      ∑ h ∈ v.heights P, v.width P h * ∑ U ∈ part h, coeff h U := by
    simp only [part,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s := v.heights P)]
    exact sum_congr rfl fun U hu =>
      v.sum_paid R (sizes U hu).1 (sizes U hu).2.1 (sizes U hu).2.2 _ _ _ _
  rw [lhs,funext ie,q.avg_sum (v.heights P) (fun h w => v.width P h * score h w),mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [q.avg_smul _ (score h),mul_left_comm p]
  exact mul_le_mul_of_nonneg_left (layer_bound h) (v.nonneg _ _)

end Reservations.Exterior.Exchange.Potential
