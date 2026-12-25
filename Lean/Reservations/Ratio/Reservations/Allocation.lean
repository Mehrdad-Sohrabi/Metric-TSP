import Reservations.CellPrices

/-!
# Construct the eight grid weights from a metric and a removal set
The four remaining-child classes use the intervals of §14.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {c x : Vec n} {s : ℝ}
abbrev Removed (n : ℕ) := Finset (Finset (Fin n))

def category (x : Vec n) (R : Removed n) (U : Finset (Fin n)) : Fin 5 :=
  if U ∈ R then 4 else
  if excess x U ≤ (y0:ℝ) then 0 else
  if excess x U ≤ (y:ℝ) then 1 else
  if excess x U < 0.4 then 2 else 3

def group (hc : IsMetric c) (x : Vec n) (s : ℝ) (R : Removed n) (j : Fin 5) :=
  ∑ U ∈ members c, if category x R U = j then arrival hc s U * excess x U else 0

theorem excess_nn (hx : x ∈ subtourLP n) {U : Finset (Fin n)} (h : U ∈ members c) :
    0 ≤ excess x U := by
  obtain ⟨ne,nu⟩ := member_info h
  rw [excess,ite_eq_right nu]
  exact sub_nonneg.mpr (hx.2.2 _ ne nu)

theorem group_nn (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (R : Removed n) (j : Fin 5) :
    0 ≤ group hc x s R j := by
  refine sum_nonneg fun U h => ?_
  split
  · exact mul_nonneg (prices_nn hc hs h).1 (excess_nn hx h)
  · exact le_rfl

theorem groups_total (hc : IsMetric c) (x : Vec n) (s : ℝ) (R : Removed n) :
    (∑ j, group hc x s R j) = paidExcess hc x s := by
  unfold group paidExcess
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  simp

theorem total_nn (hc : IsMetric c) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (f : ℝ → ℝ) (nn : ∀ t, 0 ≤ f t) : 0 ≤ chargeTotal hc s f :=
  sum_nonneg fun t ht => mul_nonneg (jump_nn hc hs ht) (nn t)

theorem fees_nn (hc : IsMetric c) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (r : Fin n) :
    0 ≤ chargeTotal hc s (roots c r) := by
  exact total_nn hc hs _ fun t => sum_nonneg fun C _ => by unfold rootFee; split <;> norm_num

def weights (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (r : Fin n) (R : Removed n) : Weights where
  e0 := group hc x s R 0
  e1 := group hc x s R 1
  e2 := group hc x s R 2
  e3 := group hc x s R 3
  removed := group hc x s R 4
  internal := internalPrice hc s x
  root := chargeTotal hc s (roots c r)
  gap := skippedExcess hc x s
  nn0 := group_nn hc hx hs R _
  nn1 := group_nn hc hx hs R _
  nn2 := group_nn hc hx hs R _
  nn3 := group_nn hc hx hs R _
  nnrem := group_nn hc hx hs R _
  nnint := total_nn hc hs (inside c x) fun t =>
    mul_nonneg (by norm_num) (sum_nonneg fun e _ => hx.1 e)
  nnroot := fees_nn hc hs r
  nngap := sum_nonneg fun U h => mul_nonneg (prices_nn hc hs h).2.2.1 (excess_nn hx h)

variable (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (r : Fin n) (R : Removed n)

theorem all_excess :
    Collection.allExcess (weights hc hx hs r R) = paidExcess hc x s := by
  have H := groups_total hc x s R
  rw [Fin.sum_univ_five] at H
  exact H

theorem allocate : Allocation hc x r s (weights hc hx hs r R) := by
  refine ⟨?_,le_rfl,le_rfl⟩
  change Collection.allExcess (weights hc hx hs r R) + skippedExcess hc x s ≤ _
  rw [all_excess,excess_total hc x hs]

theorem exact_total (hn : 3 ≤ n) (unit : lpCost c x = 1)
    {T : Finset (Label n)} (ht : IsKruskal (-c) T) :
    (weights hc hx hs r R).sum = 2*(metricData hn hc hx unit ht).H s := by
  rw [decomposition hn hc hx unit ht r s,← excess_total hc x hs,
    ← all_excess hc hx hs r R]
  unfold Weights.sum Collection.allExcess Collection.We
  change _ = _ + chargeTotal hc s (roots c r) + internalPrice hc s x
  simp only [weights]
  ring

theorem formation (hn : 3 ≤ n) (unit : lpCost c x = 1)
    {T : Finset (Label n)} (ht : IsKruskal (-c) T) :
    (1-(chi:ℝ))*(Collection.allExcess (weights hc hx hs r R) + (weights hc hx hs r R).gap)/2
      ≤ mergeGap c x T s := by
  rw [gap_exact hn hc hx unit ht r,all_excess]
  change (1-(chi:ℝ))*(paidExcess hc x s + skippedExcess hc x s)/2 ≤ _
  rw [excess_total hc x hs]
  have h := mul_nonneg (sub_nonneg.mpr chi_lt.le) (fees_nn hc hs r)
  linarith only [h]

end Reservations.Grid
