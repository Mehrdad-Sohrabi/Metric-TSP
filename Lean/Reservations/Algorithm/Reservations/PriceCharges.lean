import Reservations.LinkLevels

/-!
# Expensive internal edges and merge refunds

The skipped high-price mass is bounded by the internal component charge
on the very same shift. The formula for Zgap below is an equality involving
the actual Kruskal tree and the LP sum at each edge's merge price.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {s a b : ℝ} {T : Finset (Label n)}

def late (s a b : ℝ) :=
  if (mu:ℝ)*basePrice s a ≤ b then basePrice s a else 0

theorem late_bound (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (ha : 0 ≤ a) (hab : a ≤ b) :
    late s a b ≤ (chi:ℝ)*(accumulated s b-accumulated s a) := by
  unfold late
  split
  · rename_i h
    have he := mul_le_mul_of_nonneg_left (next_grid hs ha h) chi_pos.le
    rw [← mul_assoc,mul_comm (chi:ℝ),mu_chi,one_mul,base_acc,base_acc] at he
    have hh : accumulated s a ≤ (chi:ℝ)*accumulated s b := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr chi_lt)
      linarith only [he]
    rw [base_acc]
    linarith only [hh]
  · exact mul_nonneg chi_pos.le (sub_nonneg.mpr (accumulated_mono hs ha hab))

theorem premium_bound (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (ha : 0 ≤ a) (hab : a ≤ b) :
    max 0 (b-(mu:ℝ)*basePrice s a) ≤ (rho:ℝ)*(accumulated s b-accumulated s a) := by
  have h : (mu:ℝ)*(1-(chi:ℝ)) = (rho:ℝ) := by
    rw [mul_sub,mu_chi,mul_one,mu_eq]; ring
  have he (z : ℝ) : (mu:ℝ)*basePrice s z = (rho:ℝ)*accumulated s z := by
    rw [base_acc,← mul_assoc,h]
  have rp : 0 < (rho:ℝ) := by exact_mod_cast (by decide +kernel : 0 < rho)
  refine max_le (mul_nonneg rp.le (sub_nonneg.mpr (accumulated_mono hs ha hab))) ?_
  rw [mul_sub,← he,← he]
  exact sub_le_sub (base_bounds hs (ha.trans hab)).2 le_rfl

def missingMass (c x : Vec n) (s : ℝ) :=
  2*∑ e ∈ edgeFinset n, late s (meetPrice c e) (c e) * x e

def overprice (c x : Vec n) (s : ℝ) :=
  ∑ e ∈ edgeFinset n, max 0 (c e-(mu:ℝ)*basePrice s (meetPrice c e))*x e

theorem missing_bound (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    missingMass c x s ≤ (chi:ℝ) * internalPrice hc s x := by
  rw [missingMass,internal_formula,mul_left_comm (chi:ℝ),mul_sum (s := edgeFinset n) (a := (chi:ℝ))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e he => ?_) (by norm_num)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (late_bound hs (meet_nn hc he) (meet_le c he)) (hx.1 e)

theorem overprice_bound (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    overprice c x s ≤ (rho:ℝ)*(internalPrice hc s x/2) := by
  rw [overprice,internal_formula,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (premium_bound hs (meet_nn hc he) (meet_le c he)) (hx.1 e)

def mergeGap (c x : Vec n) (T : Finset (Label n)) (s : ℝ) :=
  lpCost (fun e => basePrice s (meetPrice c e)) x - ∑ e ∈ T, basePrice s (c e)

theorem gap_exact (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) T) (r : Fin n) (s : ℝ) :
    mergeGap c x T s = (1-(chi:ℝ))/2 *
      (chargeTotal hc s (cells c x) + chargeTotal hc s (roots c r)) := by
  have sum := decomposition hn hc hx unit ht r s
  rw [defect_price hn hc hx unit ht s] at sum
  have h := internal_formula hc s x
  unfold internalPrice at h
  unfold mergeGap lpCost
  simp only [base_acc,mul_assoc,← mul_sum]
  unfold lpCost at sum
  simp only [sub_mul,sum_sub_distrib] at h
  have eq : (∑ e ∈ edgeFinset n, accumulated s (meetPrice c e) * x e) -
      (∑ e ∈ T, accumulated s (c e)) =
      (chargeTotal hc s (cells c x)+chargeTotal hc s (roots c r))/2 := by
    linarith only [sum,h]
  rw [← mul_sub,eq]
  ring
end Reservations.Grid
