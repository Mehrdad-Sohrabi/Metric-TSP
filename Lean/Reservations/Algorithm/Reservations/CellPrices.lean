import Reservations.LayerCells
import Reservations.PriceCharges
import Reservations.Collection

/-!
# Paying the component, skipped-level and internal budgets

The cells are the actual connected components of the threshold graphs.
Parents and formation prices here are price functions on vertex sets.
If a raw component never appears on the shifted grid its two prices are
set to zero. The same formula covers singleton and free components.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {s : ℝ} {U : Finset (Fin n)}

def arrival (hc : IsMetric c) (s : ℝ) (U : Finset (Fin n)) :=
  if basePrice s (start hc U) < basePrice s (last c U) then basePrice s (last c U) else 0

def birth (hc : IsMetric c) (s : ℝ) (U : Finset (Fin n)) :=
  if basePrice s (start hc U) < basePrice s (last c U) then basePrice s (start hc U) else 0

def skipped (hc : IsMetric c) (s : ℝ) (U : Finset (Fin n)) :=
  (arrival hc s U - (mu:ℝ)*birth hc s U)/(rho:ℝ)

def lifetime (hc : IsMetric c) (s : ℝ) (U : Finset (Fin n)) :=
  accumulated s (last c U)-accumulated s (start hc U)

theorem prices_nn (hc : IsMetric c) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (h : U ∈ members c) :
    0 ≤ arrival hc s U ∧ 0 ≤ birth hc s U ∧ 0 ≤ skipped hc s U ∧
    birth hc s U ≤ arrival hc s U := by
  obtain ⟨a,b⟩ := bounds hc h
  have rn : 0 < (rho:ℝ) := by exact_mod_cast (by decide +kernel : 0 < rho)
  unfold skipped birth arrival
  split
  · rename_i lt
    exact ⟨base_nonneg hs (a.trans b),base_nonneg hs a,
      div_nonneg (sub_nonneg.mpr (interval_gap hs a lt (a.trans b))) rn.le,lt.le⟩
  · simp

theorem diff_price (hc : IsMetric c) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (h : U ∈ members c) :
    arrival hc s U - birth hc s U = (1-(chi:ℝ))*lifetime hc s U := by
  have H := base_mono hs (bounds hc h).1 (bounds hc h).2
  unfold lifetime arrival birth
  rw [mul_sub,← base_acc,← base_acc]
  split
  · rfl
  · rename_i hn
    rw [le_antisymm H (le_of_not_gt hn),sub_self,sub_self]

theorem life_price (hc : IsMetric c) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (h : U ∈ members c) :
    arrival hc s U + skipped hc s U = lifetime hc s U := by
  have rp : 0 < (rho:ℝ) := by exact_mod_cast (by decide +kernel : 0 < rho)
  have r : (mu:ℝ)*(1-(chi:ℝ)) = (rho:ℝ) := by rw [mul_sub,mu_chi,mul_one,mu_eq]; ring
  have d := congrArg (fun a : ℝ => (mu:ℝ)*a) (diff_price hc hs h)
  rw [← mul_assoc (mu:ℝ) (1-(chi:ℝ)),r,mul_sub,mu_eq] at d
  unfold skipped
  rw [mu_eq]
  field_simp
  linarith only [d]

theorem birth_price (hc : IsMetric c) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (h : U ∈ members c) :
    birth hc s U = (chi:ℝ)*arrival hc s U - (1-(chi:ℝ))*skipped hc s U := by
  have H := diff_price hc hs h
  rw [← life_price hc hs h] at H
  linarith

def paidExcess (hc : IsMetric c) (x : Vec n) (s : ℝ) :=
  ∑ U ∈ members c, arrival hc s U * excess x U

def skippedExcess (hc : IsMetric c) (x : Vec n) (s : ℝ) :=
  ∑ U ∈ members c, skipped hc s U * excess x U

def regionCost (hc : IsMetric c) (x : Vec n) (r : Fin n) (s : ℝ) :=
  ∑ U ∈ members c, birth hc s U * cellCharge x r U

theorem excess_total (hc : IsMetric c) (x : Vec n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    paidExcess hc x s + skippedExcess hc x s = chargeTotal hc s (cells c x) := by
  unfold cells
  rw [paidExcess,skippedExcess,← sum_add_distrib,cell_sum hc s (excess x) (by simp [excess])]
  refine sum_congr rfl fun U h => ?_
  rw [← add_mul,life_price hc hs h]
  rfl

theorem refund (hc : IsMetric c) (x : Vec n) (r : Fin n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    regionCost hc x r s ≤ (chi:ℝ)*paidExcess hc x s -
      (1-(chi:ℝ))*skippedExcess hc x s + chargeTotal hc s (roots c r) := by
  unfold roots
  rw [regionCost,paidExcess,skippedExcess,cell_sum hc s (rootFee r) (by simp [rootFee]),
      mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun U h => ?_
  have nn : 0 ≤ rootFee r U := by unfold rootFee; split <;> norm_num
  obtain ⟨_,_,pos,le⟩ := prices_nn hc hs h
  have lt : birth hc s U ≤ lifetime hc s U := by rw [← life_price hc hs h]; linarith
  rw [root_split,mul_add,← mul_assoc,← mul_assoc (1-(chi:ℝ)),← sub_mul,← birth_price hc hs h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right lt nn)
end Reservations.Grid
