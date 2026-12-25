import CloudSideSearch
import MetricTSP.Algorithm.Edges

/-!
# Building integer objectives from the binary Held–Karp input

The coordinates of the subtour point are supplied in undirected edge
order. Each rational is scaled by a common denominator. Internal wall
vertices and all city potentials have zero objective coefficient.
-/
namespace Reservations.Paper.SmallCut
open MetricTSP Finset TSPGap Admissible
set_option maxHeartbeats 1200000

def quantity (n : ℕ) (D : List ℕ) (xs : List ℚ) (k : ℕ) : ℚ :=
  let i := (k-n) / n
  let j := (k-n) % n
  if k < n then 0 else
    if D.contains i || D.contains j then 0 else edgeEntry n xs i j

def amounts (n : ℕ) (D : List ℕ) (xs : List ℚ) :=
  (List.range (dim n)).map (quantity n D xs)

def denominator (xs : List ℚ) := (xs.map Rat.den).prod
def clear (m : ℕ) (q : ℚ) : ℤ := q.num * (↑(m / q.den) : ℤ)
def integerize (xs : List ℚ) := xs.map (clear (denominator xs))
def coefficients (n : ℕ) (D : List ℕ) (xs : List ℚ) := integerize (amounts n D xs)

theorem denominator_pos (xs : List ℚ) : 0 < denominator xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons a xs ih =>
    unfold denominator at *
    rw [List.map_cons,List.prod_cons]
    exact Nat.mul_pos a.den_pos ih

theorem clear_value {q : ℚ} {xs : List ℚ} (hm : q ∈ xs) :
    (clear (denominator xs) q : ℝ) = (denominator xs : ℝ) * q := by
  have hd : q.den ∣ denominator xs := List.dvd_prod (List.mem_map.mpr ⟨q,hm,rfl⟩)
  have he : (q.den : ℝ) * ((denominator xs / q.den : ℕ) : ℝ) = (denominator xs : ℝ) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' hd]
  have hn : (q.num : ℝ) = (q : ℝ) * q.den := by
    have hn : (q.num : ℚ) = q * (q.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp q.num_div_den
    exact_mod_cast congrArg (fun t : ℚ => (t : ℝ)) hn
  unfold clear
  rw [Int.cast_mul,Int.cast_natCast,hn,mul_assoc,he,mul_comm]

variable {n : ℕ} (D : List ℕ) (xs : List ℚ)

theorem coefficient_value (k : Fin (dim n)) :
    ((coefficients n D xs).getD k.val 0 : ℝ) =
      (denominator (amounts n D xs) : ℝ) * (quantity n D xs k.val : ℝ) := by
  have hm : quantity n D xs k.val ∈ amounts n D xs :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr k.isLt,rfl⟩
  rw [← clear_value hm]
  simp only [coefficients,integerize,amounts,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range k.isLt]
  rfl

theorem quantity_arc (i j : Fin n) :
    quantity n D xs (slot n i j) =
      if D.contains i.val || D.contains j.val then 0 else edgeEntry n xs i.val j.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  unfold quantity slot
  simp only [Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt j.isLt,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,
    ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right n _))]

theorem coefficients_correct :
    Represents (edgeVec n xs) (members n D) (coefficients n D xs)
      (denominator (amounts n D xs)) := by
  refine ⟨Nat.cast_pos.mpr (denominator_pos _),?_,?_⟩
  · intro i
    have h := coefficient_value D xs (city i)
    rw [city_val] at h
    exact h.trans (by simp [quantity,i.isLt])
  · intro i j
    have h := coefficient_value D xs (arc i j)
    rw [arc_val,quantity_arc] at h
    rw [h,scaleAt,edgeVec_mk]
    simp only [Bool.or_eq_true,List.contains_iff_mem,mem_members]
    split <;> simp

/-- The list program takes a unary city bound, root, wall and the original
rational edge list. -/
def candidates (solver : Solver) (n r : ℕ) (D : List ℕ) (xs : List ℚ) :=
  search solver n r D (coefficients n D xs)

theorem candidates_length (solver : Solver) (n r : ℕ) :
    (candidates solver n r D xs).length = n^4 :=
  search_length .. 

theorem candidates_covers (solver : Solver) (r : Fin n)
    (hx : edgeVec n xs ∈ subtourLP n) (hr : r ∉ members n D)
    (hD : cutSum (edgeVec n xs) (members n D) ≤ 4)
    (hs : ∀ p : Pins n, (∃ y, legal r p y) →
      optimal r p (coefficients n D xs)
        (result n (solver (target n r.val (coefficients n D xs) (tags p))))) :
    ∀ I, Side (edgeVec n xs) (members n D) r I →
      ∃ L ∈ candidates solver n r.val D xs, members n L = I :=
  search_covers solver hx hr hD (coefficients_correct D xs) hs

end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.coefficients_correct
#print axioms Reservations.Paper.SmallCut.candidates_covers

