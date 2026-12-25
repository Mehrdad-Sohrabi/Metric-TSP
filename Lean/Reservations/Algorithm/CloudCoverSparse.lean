import CloudSideLinear

/-! A sparse row uses two lists of addresses. The first marks the
positive summands, the second marks the negative summands. Repeated
addresses are counted with multiplicity. -/
namespace Reservations.Paper.DirectedLP
open Finset Matrix SmallCut
set_option maxHeartbeats 1500000

abbrev Sparse := List ℕ × List ℕ × ℤ

def marks (is : List ℕ) (k : ℕ) : ℤ := (is.filter (fun j => j == k)).length

def row (n : ℕ) (r : Sparse) : Record :=
  (vec n (fun k => marks r.1 k - marks r.2.1 k), r.2.2)

noncomputable section

variable {n : ℕ} {V : Type} [Fintype V]

def total (v : Fin n → ℝ) (is : List ℕ) :=
  ∑ k, (marks is k.val : ℝ) * v k

theorem sparse_iff (v : Fin n → ℝ) (A B : List ℕ) (d : ℤ) :
    satisfies v (row n (A,B,d)) ↔ total v A - total v B ≤ (d:ℝ) := by
  change evaluate v (vec _ _) ≤ _ ↔ _
  rw [evaluate_vec]
  simp only [Int.cast_sub,sub_mul,sum_sub_distrib,total]
  rfl

@[simp] theorem total_nil (v : Fin n → ℝ) : total v [] = 0 := by simp [total,marks]

theorem total_cons (v : Fin n → ℝ) (a : Fin n) (is : List ℕ) :
    total v (a.val::is) = v a + total v is := by
  have cons (k : ℕ) : marks (a.val::is) k = oneAt a.val k + marks is k := by
    by_cases e : a.val = k
    · simp [marks,oneAt,e,add_comm]
    simp [marks,oneAt,e]
  unfold total
  simp only [cons,Int.cast_add,add_mul,sum_add_distrib,coordinate]

theorem total_append (v : Fin n → ℝ) (is js : List ℕ) :
    total v (is ++ js) = total v is + total v js := by
  simp [total,marks,List.filter_append,add_mul,sum_add_distrib]

def addresses (a : V → Fin n) :=
  (univ : Finset V).toList.map fun i => (a i).val

def selected (a : V → Fin n) (P : V → Prop) [DecidablePred P] :=
  (univ : Finset V).toList.flatMap fun i => if P i then [(a i).val] else []

theorem total_flat (v : Fin n → ℝ) (L : V → List ℕ) :
    total v ((univ : Finset V).toList.flatMap L) = ∑ i, total v (L i) := by
  rw [←Finset.sum_map_toList]
  generalize (univ : Finset V).toList = A
  induction A with
  | nil => simp
  | cons i A ih => simp [total_append,ih]

theorem total_addresses (v : Fin n → ℝ) (a : V → Fin n) :
    total v (addresses a) = ∑ i, v (a i) := by
  rw [←Finset.sum_map_toList]
  unfold addresses
  generalize (univ : Finset V).toList = A
  induction A with
  | nil => simp
  | cons i A ih => simp [total_cons,ih]

theorem total_selected (v : Fin n → ℝ) (a : V → Fin n) (P : V → Prop) [DecidablePred P] :
    total v (selected a P) = ∑ i, (if P i then (1:ℝ) else 0) * v (a i) := by
  rw [selected,total_flat]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h,total_cons]

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.total_selected
