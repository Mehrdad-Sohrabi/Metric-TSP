import RecursiveTSP.Grid

/-!
# Distinct prices and the two threshold budgets

All charges use the components of the graph of strictly cheaper labels.
For the lower budget, cuts are charged at a lower threshold while internal
edges are charged at the next threshold. The proof pays these from disjoint
parts of the same defect even when both thresholds are merger prices.
-/

noncomputable section

namespace RecursiveTSP.Price

open Finset TSPGap Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}

structure Grid (c x : Sym2 (Fin n) → ℝ) where
  u : ℝ
  hu : u ∈ Set.Ioo 1 1.0046
  summable : Summable (fun i : ℤ => (1.0046^i * u) * defect c x (1.0046^i * u))

namespace Grid

variable (d : Grid c x)

def s (i : ℤ) : ℝ := 1.0046^i * d.u
def F (i : ℤ) := low c (d.s i)
def H : ℝ := ∑' i : ℤ, d.s i * defect c x (d.s i)
def cut (r : Fin n) (i : ℤ) : ℝ :=
  ∑ C : (edgeGraph (d.F i)).ConnectedComponent, cellCharge x r (compVerts C)
def excess (i : ℤ) : ℝ :=
  ∑ C : (edgeGraph (d.F i)).ConnectedComponent, (cutSum x (compVerts C) - 2)
def inside (i : ℤ) : ℝ := ∑ e ∈ withinCells (d.F i) \ d.F i, x e
/-- All labels between different children of the same upper cell,
with price at least the upper threshold. -/
def overMass (i : ℤ) : ℝ :=
  ∑ e ∈ (withinCells (d.F (i+1)) \ d.F (i+1)) \ withinCells (d.F i), x e

theorem exists_good {T : Finset (Sym2 (Fin n))} (hn : 1 ≤ n) (hT : IsKruskal (-c) T)
    (hc : ∀ e, 0 ≤ c e) (hx : x ∈ subtourLP n) :
    ∃ d : Grid c x, 0.0046*d.H ≤ 1.0046 * (lpCost c x - ∑ e ∈ T, c e) := by
  obtain ⟨u, hu, hs, hh⟩ := exists_grid hn hT hc hx
  exact ⟨⟨u,hu,hs⟩,hh⟩

theorem positive (i : ℤ) : 0 < d.s i :=
  mul_pos (zpow_pos (by norm_num) _) (zero_lt_one.trans d.hu.1)

theorem succ (i : ℤ) : d.s (i+1) = 1.0046*d.s i := by
  unfold s
  rw [zpow_add₀ (by norm_num : (1.0046 : ℝ) ≠ 0), zpow_one]
  ring

theorem monotone : Monotone d.s := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hij)
    (zero_lt_one.trans d.hu.1).le

theorem F_mono : Monotone d.F := by
  intro i j hij e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans_le (d.monotone hij)⟩

theorem cut_eq (r : Fin n) (i : ℤ) : d.cut r i = d.excess i + 2 := by
  let R := (edgeGraph (d.F i)).connectedComponentMk r
  have h : ∀ C : (edgeGraph (d.F i)).ConnectedComponent,
      cellCharge x r (compVerts C) =
        cutSum x (compVerts C) - 2 + (if R = C then 2 else 0) := by
    intro C
    by_cases h' : R = C
    · rw [cellCharge, ite_eq_left (mem_compVerts.mpr h'), ite_eq_left h']
      ring
    · rw [cellCharge, ite_eq_right (mt mem_compVerts.mp h'), ite_eq_right h', add_zero]
  unfold cut excess
  simp_rw [h]
  rw [sum_add_distrib]
  simp

theorem inside_nonneg (hx : x ∈ subtourLP n) (i : ℤ) : 0 ≤ d.inside i :=
  sum_nonneg (fun e _ => hx.1 e)

theorem cut_nonneg (hx : x ∈ subtourLP n) (r : Fin n) (i : ℤ) : 0 ≤ d.cut r i :=
  sum_nonneg (fun C _ => cellCharge_nonneg hx r (compVerts_nonempty C))

theorem over_le (hx : x ∈ subtourLP n) (i : ℤ) : d.overMass i ≤ d.inside (i + 1) :=
  sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => hx.1 e)

theorem split_costs (hx : x ∈ subtourLP n) (r : Fin n) (I : Finset ℤ) :
    (∑ i ∈ I, d.s i * d.cut r i) + 2 * (∑ i ∈ I, d.s i * d.inside i) ≤ 2*d.H := by
  have h' : (∑ i ∈ I, d.s i * defect c x (d.s i)) ≤ d.H :=
    d.summable.sum_le_tsum I (fun i _ => mul_nonneg (d.positive i).le (defect_nonneg hx r c _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have h : defect c x (d.s i) = d.cut r i / 2 + d.inside i := threshold_defect hx r c _
  rw [h]
  exact le_of_eq (by ring)

/-- Move an internal charge to the next threshold. -/
theorem move {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i) (I : Finset ℤ) :
    (∑ i ∈ I, d.s i * f (i + 1)) ≤ ∑ i ∈ I.image (·+1), d.s i * f i := by
  rw [sum_image (by intro i _ j _ h; exact add_right_cancel h)]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (d.monotone (by omega)) (hf _)

theorem move_over (hx : x ∈ subtourLP n) (I : Finset ℤ) :
    (∑ i ∈ I, d.s i * d.overMass i) ≤ ∑ i ∈ I.image (·+1), d.s i * d.inside i :=
  (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (d.over_le hx i) (d.positive i).le)).trans
    (d.move (d.inside_nonneg hx) I)

/-- (7), with all lower cells included. In a merger layer every cell is
proper, so discarding cells which do not merge can only reduce the bill. -/
theorem lower_budget (hx : x ∈ subtourLP n) (r : Fin n) (I : Finset ℤ) :
    (∑ i ∈ I, d.s i * (2*d.overMass i + d.excess i)) + 2 * (∑ i ∈ I, d.s i) ≤ 2*d.H := by
  let J := I ∪ I.image (·+1)
  have hcut : (∑ i ∈ I, d.s i * d.cut r i) ≤ ∑ i ∈ J, d.s i * d.cut r i :=
    sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun i _ _ => mul_nonneg (d.positive i).le (d.cut_nonneg hx r i))
  have hin : (∑ i ∈ I, d.s i * d.overMass i) ≤ ∑ i ∈ J, d.s i * d.inside i :=
    (d.move_over hx I).trans (sum_le_sum_of_subset_of_nonneg subset_union_right
      (fun i _ _ => mul_nonneg (d.positive i).le (d.inside_nonneg hx i)))
  have heq : (∑ i ∈ I, d.s i * (2*d.overMass i + d.excess i)) + 2 * (∑ i ∈ I, d.s i) =
      (∑ i ∈ I, d.s i * d.cut r i) + 2 * (∑ i ∈ I, d.s i * d.overMass i) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [d.cut_eq]; ring
  rw [heq]
  linarith only [hcut, hin, d.split_costs hx r J]

/-- (8), with all upper cells included. -/
theorem upper_budget (hx : x ∈ subtourLP n) (r : Fin n) (I : Finset ℤ) :
    (∑ i ∈ I, d.s i * (d.cut r (i+1) + 2*d.overMass i)) ≤ 2*d.H := by
  have hcut := d.move (d.cut_nonneg hx r) I
  have hin := d.move_over hx I
  have heq : (∑ i ∈ I, d.s i * (d.cut r (i+1) + 2*d.overMass i)) =
      (∑ i ∈ I, d.s i * d.cut r (i+1)) + 2 * (∑ i ∈ I, d.s i * d.overMass i) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [heq]
  linarith only [hcut, hin, d.split_costs hx r (I.image (·+1))]

end Grid
end RecursiveTSP.Price
