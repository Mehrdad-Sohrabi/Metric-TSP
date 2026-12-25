import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Signed balances and the quantitative excess of available early mass.
The debit spent on a split and the concentration levy refer to the same row.
Keeping the levy on each row preserves the unused credit of the other rows. -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open Finset Classical
variable {ι : Type*}

/-- Refund the per-row levy before separating the positive part. -/
theorem signed_sum (A : Finset ι) (p b : ι → ℝ) (pending : ι → Prop)
    (support : ∀ i, 0 < p i → pending i) :
    (∑ i ∈ A.filter pending, max 0 (p i)) - (∑ i ∈ A, b i) -
      (∑ i ∈ A, max 0 (-p i)) =
    (∑ i ∈ A.filter (fun i => b i < p i), (p i - b i)) -
      (∑ i ∈ A, max 0 (b i - p i)) := by
  simp only [sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : (if pending i then max 0 (p i) else 0) - max 0 (-p i) = p i := by
    rcases lt_or_ge 0 (p i) with hp|hp
    · rw [ite_eq_left (support i hp),max_eq_right hp.le,max_eq_left (neg_nonpos.mpr hp.le),sub_zero]
    rw [max_eq_left hp,max_eq_right (neg_nonneg.mpr hp),ite_self,zero_sub,neg_neg]
  rcases lt_or_ge (b i) (p i) with hi|hi
  · rw [ite_eq_left hi,max_eq_left (sub_nonpos.mpr hi.le)]
    linarith only [h]
  rw [ite_eq_right hi.not_gt,max_eq_right (sub_nonneg.mpr hi)]
  linarith only [h]

/-- If the local bill survives its own levy, the excess usable mass over
two has both a uniform positive lower bound and a term for its remaining bill. -/
theorem expansion {p b w F m u δ a : ℝ}
    (price : 0 ≤ w) (threshold : w * 0.166 ≤ w * F)
    (deficit : 0 ≤ w * δ) (balance : 0 ≤ a)
    (pool : w * 0.025 * (2 * F - δ) ≤ w * 0.025 * (m - 2) + 2 * a)
    (fee : 18.55 * (w * 0.0105 * (m - u)) ≤ b)
    (bill : p ≤ w * (0.062563 - 0.519 * δ) - 19.66 * a)
    (pos : b < p) :
    5 * (p - b) < w * (u - 2.01) := by
  linarith only [price,threshold,deficit,balance,pool,fee,bill,pos]

/-- The two subfamilies incur separate upper bounds. The residual sum
is the signed amount after the levy, restricted to unserved rows. -/
theorem split_cost (A : Finset ι) (f : ι → ℝ) (q t : ι → Prop) {a b : ℝ}
    (early : (∑ i ∈ A.filter q, f i) ≤ a)
    (late : (∑ i ∈ (A.filter fun i => ¬q i).filter t, f i) ≤ b) :
    (∑ i ∈ A, f i) ≤ (∑ i ∈ A.filter (fun i => ¬(q i ∨ t i)), f i) + (a + b) := by
  have eq : (A.filter fun i => ¬q i).filter (fun i => ¬t i) =
      A.filter (fun i => ¬(q i ∨ t i)) := by
    ext i
    simp only [mem_filter,not_or,and_assoc]
  have h := sum_filter_add_sum_filter_not (A.filter fun i => ¬q i) t f
  rw [eq] at h
  linarith only [early,late,h,sum_filter_add_sum_filter_not A q f]

/-- The selected insertions cover the prices of all sites. Only the
discarded rows need the worst-case coefficient. The selected rows keep
their exact bills, which may be arbitrarily smaller. -/
theorem replace_discarded {S A : Finset ι} (p w : ι → ℝ) (units : ι → ℕ)
    (sub : A ⊆ S) (cap : ∀ i ∈ S, p i ≤ 0.062563 * w i)
    (cover : (∑ i ∈ S, w i) ≤ ∑ i ∈ A, (units i:ℝ) * w i) :
    (∑ i ∈ S, p i) ≤ ∑ i ∈ A, (p i + 0.062563 * (((units i:ℝ) - 1) * w i)) := by
  have h := sum_le_sum_of_subset_of_nonneg sub
    (f:=fun i => 0.062563 * w i - p i) (fun i hi _ => sub_nonneg.mpr (cap i hi))
  simp only [sum_sub_distrib,← mul_sum] at h
  simp only [sub_mul,one_mul,sum_add_distrib,← mul_sum,sum_sub_distrib]
  linarith only [h,cover]

theorem first_charge {p w g : ℝ} (pos : 0 ≤ p) (nn : 0 ≤ w)
    (gain : p + 0.0491 * w ≤ 4.47 * g) : p + 0.062563 * w ≤ 5.70 * g := by
  linarith only [pos,nn,gain]

theorem next_charge {p w g : ℝ} (pos : 0 ≤ p) (nn : 0 ≤ w)
    (gain : p + 0.0044 * w ≤ 2.68 * g) : p ≤ 5.70 * g := by
  linarith only [pos,nn,gain]

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.expansion
