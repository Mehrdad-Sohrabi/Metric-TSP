import CloudSideLinear

/-!
# Objective and optimization guarantee for the small-cut search

The input LP coefficients have a common positive integer scaling. Zero
coefficients are used at the city potentials and on arcs incident to the
wall. No hypothesis on reduced denominators is needed.
-/
noncomputable section
namespace Reservations.Paper.SmallCut
open Finset TSPGap Admissible
set_option maxHeartbeats 1400000
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D I : Finset (Fin n)}
  {r : Fin n} {p : Pins n} {c : List ℤ} {w : ℝ}

def scaleAt (x : Sym2 (Fin n) → ℝ) (D : Finset (Fin n)) (w : ℝ) (i j : Fin n) :=
  if i ∈ D ∨ j ∈ D then 0 else w * x s(i,j)

structure Represents (x : Sym2 (Fin n) → ℝ) (D : Finset (Fin n)) (c : List ℤ) (w : ℝ) : Prop where
  pos : 0 < w
  cityCost : ∀ i : Fin n, (c.getD i.val 0 : ℝ) = 0
  arcCost : ∀ i j : Fin n, (c.getD (slot n i j) 0 : ℝ) = scaleAt x D w i j

theorem Represents.value (hc : Represents x D c w) (v : Fin (dim n) → ℝ) :
    evaluate v c = w * objective x D (slacks v) := by
  have hs : (∑ i : Fin n, (c.getD (city i).val 0 : ℝ) * v (city i)) = 0 := by
    exact sum_eq_zero fun i _ => by rw [city_val,hc.cityCost,zero_mul]
  unfold evaluate dim
  rw [Fin.sum_univ_add]
  change (∑ i : Fin n, (c.getD (city i).val 0 : ℝ) * v (city i)) + _ = _
  rw [hs,zero_add]
  let g := fun k : Fin (n*n) => (c.getD (Fin.natAdd n k).val 0 : ℝ) * v (Fin.natAdd n k)
  have h := Fintype.sum_equiv (finProdFinEquiv (m:=n) (n:=n))
    (fun a : Fin n × Fin n => (c.getD (arc a.1 a.2).val 0 : ℝ) * slacks v a.1 a.2)
    g (fun _ => rfl)
  change (∑ k, g k) = _
  rw [← h,Fintype.sum_prod_type]
  have hd : Dᶜ = univ.filter (fun i => i ∉ D) := by ext i; simp
  unfold objective
  rw [hd,sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ D
  · rw [ite_eq_right (not_not.mpr hi),mul_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [arc_val,hc.arcCost,scaleAt,ite_eq_left (Or.inl hi),zero_mul]
  rw [ite_eq_left hi,sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [arc_val,hc.arcCost]
  by_cases hj : j ∈ D <;> simp [scaleAt,hi,hj,mul_assoc]

def optimal (r : Fin n) (p : Pins n) (c : List ℤ) (v : Fin (dim n) → ℝ) :=
  legal r p v ∧ ∀ y, legal r p y → evaluate v c ≤ evaluate y c

theorem objective_lower (hx : x ∈ subtourLP n) (hc : Represents x D c w)
    {v : Fin (dim n) → ℝ} (hv : legal r p v) : 0 ≤ evaluate v c := by
  rw [hc.value]
  exact mul_nonneg hc.pos.le (objective_nn hx (legal_iff.mp hv))

theorem compare_cut (hc : Represents x D c w)
    {v : Fin (dim n) → ℝ} (hv : optimal r p c v) (hi : feasible D r p I) :
    objective x D (slacks v) ≤ objective x D (links I) := by
  have hlegal : legal r p (encode (indicator I) (links I)) := by
    rw [legal_iff,potentials_encode,slacks_encode]
    exact indicator_feasible hi
  have h := hv.2 _ hlegal
  rw [hc.value,hc.value,slacks_encode] at h
  exact le_of_mul_le_mul_left h hc.pos

theorem optimization_covers (hx : x ∈ subtourLP n) (hr : r ∉ D)
    (hD : cutSum x D ≤ 4) (hc : Represents x D c w) (hi : Side x D r I) :
    ∃ p : Pins n, (∃ y, legal r p y) ∧
      ∀ v, optimal r p c v → ∃ u, shore D (potentials v) (potentials v u) = I := by
  obtain ⟨p,hp,select⟩ := capture hx hr hD hi
  refine ⟨p,⟨encode (indicator I) (links I),?_⟩,?_⟩
  · rw [legal_iff,potentials_encode,slacks_encode]
    exact indicator_feasible hp
  · exact fun v hv => select _ _ (legal_iff.mp hv.1) (compare_cut hc hv hp)
end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.optimization_covers

