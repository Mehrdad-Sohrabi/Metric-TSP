import Reservations.SpokeAverage

/-! Include the actual completion fee in the maximization over a common
cutoff. The tour is selected at one cell. The upper bound uses the mean
fee across cells, so one expensive cell cannot determine the whole bill. -/
noncomputable section
namespace Reservations.Spokes
open Finset Classical PriceIntervals
set_option maxHeartbeats 1800000
variable {events : Finset ℝ} (P : Partition events)

def meanPayment (f : Cell → ℝ) := (∑ t ∈ P.cells, mass t * f t) / length

theorem meanPayment_exact (f : Cell → ℝ) :
    length * meanPayment P f = ∑ t ∈ P.cells, mass t * f t := by
  rw [meanPayment,mul_div_cancel₀ _ pos.ne']

theorem meanPayment_le {f : Cell → ℝ} {a b : ℝ}
    (pay : ∀ t ∈ P.cells, f t ≤ a*cutoff t+b) : meanPayment P f ≤ a*meanHeight+b := by
  apply le_of_mul_le_mul_left _ pos
  rw [meanPayment_exact,←mean_affine P]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (pay _ ht) (P.positive (by norm_num) ht).le

theorem choose_after_fee (J : Finset ℤ) (s v b : ℤ → ℝ) (D : ℤ → Cell → ℝ)
    (G fee : Cell → ℝ) (hs : ∀ j ∈ J, 0 ≤ s j) (hv : ∀ j ∈ J, 0 ≤ v j)
    (hd : ∀ j ∈ J, ∀ a ∈ P.cells, 0 ≤ D j a)
    (cover : ∀ j ∈ J, (∑ a ∈ P.cells, width a * D j a)/2 ≤ b j) (A Z C : ℝ)
    (claims : ∀ a ∈ P.cells, A*cutoff a + Z ≤
      2.70*G a + C + ∑ j ∈ J, penalty (s j) (v j) (D j) a) :
    ∃ a ∈ P.cells, A*meanHeight + Z ≤
      2.70*(G a - fee a + meanPayment P fee) + C + ∑ j ∈ J, budget (s j) (v j) (b j) := by
  have hn : P.cells.Nonempty := by
    by_contra! h
    have eq := P.mean (by norm_num)
    rw [h,sum_empty] at eq
    norm_num at eq
  obtain ⟨a,ha,best⟩ := exists_max_image _ (fun t => G t - fee t) hn
  refine ⟨a,ha,le_of_mul_le_mul_left ?_ pos⟩
  have bound := sum_le_sum (s := J) fun j hj =>
    cost_bound P (s j) (v j) (b j) (D j) (hs j hj) (hv j hj) (hd j hj) (cover j hj)
  rw [sum_comm,←mul_sum] at bound
  have point (t) (ht : t ∈ P.cells) :
      mass t*(A*cutoff t+Z) ≤ mass t*(2.70*(G a - fee a) + C) +
        (∑ j ∈ J, mass t*penalty (s j) (v j) (D j) t) + 2.70*(mass t*fee t) := by
    rw [←mul_sum,←mul_add,mul_left_comm (2.70:ℝ) (mass t),←mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.positive (by norm_num) ht).le
    linarith only [claims t ht,best _ ht]
  have eq := sum_le_sum point
  have total : (∑ x ∈ P.cells, mass x) = length := P.exact
  have extra : (∑ t ∈ P.cells, 2.70*(mass t*fee t)) = 2.70*(length * meanPayment P fee) := by
    rw [meanPayment_exact,mul_sum]
  rw [mean_affine P,sum_add_distrib,sum_add_distrib,←sum_mul,total,extra] at eq
  linarith only [eq,bound]

end Reservations.Spokes
#print axioms Reservations.Spokes.choose_after_fee
