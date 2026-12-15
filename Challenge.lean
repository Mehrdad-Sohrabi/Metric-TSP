import Mathlib

/-!
# Metric TSP and the subtour relaxation

This file is the specification for Lake Comparator. It imports only Mathlib.
Solution.lean proves the same statement independently of this file.

The cost of a tour is the sum on the consecutive pairs in v :: order.
The permutation ends at v, so the closing edge is included. The symmetric
LP objective counts each unordered edge twice and is divided by two.
-/

namespace PaperAudit
open Finset

theorem permutation_tour_bound {n : ℕ} (hn : 3 ≤ n)
    (c x : Fin n → Fin n → ℝ)
    (cs : ∀ i j, c i j = c j i)
    (cn : ∀ i j, 0 ≤ c i j)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (xs : ∀ i j, x i j = x j i)
    (xn : ∀ i j, 0 ≤ x i j)
    (xd : ∀ i, x i i = 0)
    (degrees : ∀ i, (∑ j, x i j) = 2)
    (cuts : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
       2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) :
    ∃ (v : Fin n) (order : List (Fin n)), order.Perm (List.finRange n) ∧
      (v :: order).getLast? = some v ∧
      (((v :: order).zip order).map (fun e => c e.1 e.2)).sum ≤
        ((14999999 : ℝ) / 10000000) * ((∑ i, ∑ j, c i j * x i j) / 2) := by
  sorry

end PaperAudit
