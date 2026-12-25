import CloudCoverProgram
import CloudSideCosts

/-! Clearing denominators before applying the ternary tie-breaker
allows exact recovery for arbitrary rational input prices. -/
namespace Reservations.Paper.DirectedLP
open Matrix Finset SmallCut
set_option maxHeartbeats 1450000
set_option maxRecDepth 7500

def coefficient (xs : List ℚ) (k : ℕ) : ℤ :=
  if k < xs.length then
    (↑((3:ℕ)^xs.length) : ℤ) * (integerize xs).getD k 0 + (↑((3:ℕ)^k) : ℤ)
  else 0

def costList (n : ℕ) (xs : List ℚ) := vec n (coefficient xs)

def task (n : ℕ) (L : List Sparse) (xs : List ℚ) : LPJob :=
  ((n,L.map (row n)),costList n xs)

def answer (solve : Solver) (n : ℕ) (L : List Sparse) (xs : List ℚ) :=
  solve (task n L xs)

noncomputable section
variable {P C : Type} {V : P → Type} {n : ℕ}
  {e : Coord V C ≃ Fin n} {xs : List ℚ}

def ordinal (e : Coord V C ≃ Fin n) (i : C) := (e (.inl i)).val

def original (e : Coord V C ≃ Fin n) (xs : List ℚ) (i : C) : ℝ := xs.getD (ordinal e i) 0

def integral (e : Coord V C ≃ Fin n) (xs : List ℚ) (i : C) : ℤ :=
  (integerize xs).getD (ordinal e i) 0

structure Front (e : Coord V C ≃ Fin n) (xs : List ℚ) : Prop where
  copy : ∀ i, ordinal e i < xs.length
  pipe : ∀ j, xs.length ≤ (e (.inr j)).val

theorem ordinal_inj (e : Coord V C ≃ Fin n) : Function.Injective (ordinal e) := by
  intro i j h
  exact Sum.inl.inj (e.injective (Fin.ext h))

theorem integral_value (h : Front e xs) (i : C) :
    decode (integral e xs) i = (denominator xs:ℝ) * original e xs i := by
  have hm : xs[ordinal e i]'(h.copy i) ∈ xs := List.getElem_mem (h.copy i)
  have eq := clear_value hm
  simp only [decode,integral,original,integerize,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem (h.copy i)]
  exact eq

theorem integral_nn (h : Front e xs) (nn : 0 ≤ original e xs) : 0 ≤ integral e xs := by
  intro i
  have hv : 0 ≤ decode (integral e xs) i := by
    rw [integral_value h]
    exact mul_nonneg (Nat.cast_nonneg _) (nn i)
  change 0 ≤ integral e xs i
  change 0 ≤ (integral e xs i:ℝ) at hv
  exact_mod_cast hv

variable [Fintype P] [Fintype C] [∀ p, Fintype (V p)]

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem scaled_score (h : Front e xs) (z : C → ℝ) :
    decode (integral e xs) ⬝ᵥ z = (denominator xs:ℝ) * (original e xs ⬝ᵥ z) := by
  simp only [dotProduct,integral_value h,mul_assoc,Finset.mul_sum]

theorem price_formula (h : Front e xs) (v : Fin n → ℝ) :
    evaluate v (costList n xs) =
      projected (decode (radix xs.length (ordinal e) (integral e xs))) ⬝ᵥ (v ∘ e) := by
  rw [costList,evaluate_vec,←Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  rcases i with i|j
  · have lt : (e (.inl i)).val < xs.length := h.copy i
    simp [coefficient,lt,projected,decode,radix,integral,ordinal]
  · simp [coefficient,not_lt.mpr (h.pipe j),projected]

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.price_formula
