import RecursiveTSP.Packing
import TSPGap.Leaves

/-!
# Pricing discounts on almost tight odd cuts

The dual estimate in equation (24) applies directly to real LP vectors.
There is no choice of orientation in the definitions below. Splitting a cut's
price between its two shores leaves both the objective and the estimate invariant.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset

variable {n : ℕ} {c x σ : Sym2 (Fin n) → ℝ} {O : Finset (Fin n)}
  {p : Finset (Fin n) → ℝ}

theorem CutPacking.weighted (h : CutPacking c O p)
    {z : Sym2 (Fin n) → ℝ} (hz : ∀ e, 0 ≤ z e) :
    (∑ S, p S * cutSum z S) ≤ lpCost c z := by
  have hs (S : Finset (Fin n)) :
      p S * cutSum z S =
      ∑ e ∈ edgeFinset n, (if e ∈ cutEdges S then p S else 0) * z e := by
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (cutEdges_subset_edgeFinset'' S),
      cutSum, mul_sum]
  simp_rw [hs]
  rw [sum_comm]
  exact sum_le_sum fun e he => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.capacity e he) (hz e)

/-- Small-cut payment. A free edge on a cut forces its price to vanish. -/
def payment (x σ : Sym2 (Fin n) → ℝ) (p : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S, if cutSum x S ≤ 2.00025 then p S * cutSum σ S else 0

def beta : ℝ := 0.00025 / (4 + 2 * 0.00025)

theorem beta_pos : 0 < beta := by norm_num [beta]
theorem beta_le_half : beta ≤ 1/2 := by norm_num [beta]

theorem CutPacking.zero_of_free (h : CutPacking c O p)
    {S : Finset (Fin n)} {e : Sym2 (Fin n)} (he : e ∈ cutEdges S)
    (hfree : c e = 0) : p S = 0 := by
  have hsum := h.capacity e (cutEdges_subset_edgeFinset'' S he)
  have lower := single_le_sum (f := fun U => if e ∈ cutEdges U then p U else 0)
    (s := univ) (fun U _ => ite_nonneg (h.nonneg U) le_rfl)
    (mem_univ S)
  rw [ite_eq_left he] at lower
  exact le_antisymm (lower.trans (hsum.trans_eq hfree)) (h.nonneg _)

theorem CutPacking.subtour_cut (h : CutPacking c O p)
    (hx : x ∈ subtourLP n) (hO : Even O.card)
    (S : Finset (Fin n)) (hp : p S ≠ 0) : 2 ≤ cutSum x S := by
  have hodd := h.odd S hp
  apply hx.2.2
  · by_contra hS
    rw [not_nonempty_iff_eq_empty.mp hS, empty_inter, card_empty, Nat.odd_iff] at hodd
    omega
  · rintro rfl
    rw [univ_inter] at hodd
    exact (Nat.not_odd_iff_even.mpr hO) hodd

/-- Equation (24). Only small cuts can generate an additional charge. -/
theorem CutPacking.discount (h : CutPacking c O p)
    (hx : x ∈ subtourLP n) (hO : Even O.card)
    (hσ : ∀ e, σ e ≤ beta * x e) :
    ∑ S, p S ≤ lpCost c x / 2 - lpCost c σ + payment x σ p := by
  let z := fun e => x e / 2 - σ e
  have hz : ∀ e, 0 ≤ z e := by
    intro e
    unfold z
    linarith [hσ e, mul_le_mul_of_nonneg_right beta_le_half (hx.1 e)]
  have hcost : lpCost c z = lpCost c x / 2 - lpCost c σ := by
    simp only [lpCost, z, mul_sub, ← mul_div_assoc, sum_sub_distrib, sum_div]
  have hpay : (∑ S, p S) ≤ (∑ S, p S * cutSum z S) + payment x σ p := by
    unfold payment
    rw [← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    by_cases hp : p S = 0
    · simp [hp]
    have hcut : cutSum z S = cutSum x S / 2 - cutSum σ S := by
      simp only [cutSum, z, sum_sub_distrib, sum_div]
    rw [hcut]
    split
    · nlinarith [mul_le_mul_of_nonneg_left (h.subtour_cut hx hO S hp) (h.nonneg S)]
    · rename_i hlarge
      have hmax : cutSum σ S ≤ beta * cutSum x S := by
        rw [cutSum, cutSum, mul_sum]
        exact sum_le_sum fun e _ => hσ e
      have hpaid : 1 ≤ cutSum x S / 2 - cutSum σ S := by
        norm_num [beta] at hmax
        linarith
      simpa using mul_le_mul_of_nonneg_left hpaid (h.nonneg S)
  exact hpay.trans (add_le_add ((h.weighted hz).trans_eq hcost) le_rfl)

end RecursiveTSP
