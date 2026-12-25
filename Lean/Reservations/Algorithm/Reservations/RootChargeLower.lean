import Reservations.LinkLevels

/-!
# The unavoidable part of the Kruskal root charge

For any selected tree edge of cost a, the root cell is proper at every
threshold t ≤ a, including ties. Summing the jumps gives a credit of
twice the accumulated price at a. This argument is independent of the
chosen root, of the subtour point, and of all reservation schedules.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : Vec n} {T : Finset (Label n)} {s : ℝ}

/-- A split level always includes the root component in its fee. -/
theorem root_at_edge (hn : 1 ≤ n) (ht : IsKruskal (-c) T)
    (r : Fin n) {e : Label n} (he : e ∈ T) {t : ℝ} (h : t ≤ c e) :
    2 ≤ roots c r t := by
  let C := (edgeGraph (low c t)).connectedComponentMk r
  have proper : compVerts C ≠ univ := by
    intro hu
    have all (i : Fin n) : (edgeGraph (low c t)).connectedComponentMk i = C :=
      mem_compVerts.mp (hu.symm ▸ mem_univ i)
    have eq : (edgeGraph (low c t)).Reachable = (edgeGraph T).Reachable := by
      funext i j
      exact propext (iff_of_true (SimpleGraph.ConnectedComponent.exact ((all i).trans (all j).symm))
        (ht.1.2.2.preconnected i j))
    have count := card_add_numComp_of_isAcyclic (subset_edgeFinset_of_isSpanningTree ht.1)
      (isAcyclic_edgeGraph_of_isSpanningTree ht.1)
    rw [ht.1.2.1] at count
    have one : numComp (low c t) = 1 := (numComp_eq_of_reachable_eq eq).trans (by omega)
    have hnum := high_rank hn ht t
    rw [one, Nat.cast_one, sub_self, Nat.cast_eq_zero, card_eq_zero] at hnum
    have hm : e ∈ T.filter (fun f => t ≤ c f) := mem_filter.mpr ⟨he,h⟩
    rw [hnum] at hm
    exact notMem_empty _ hm
  have fee : rootFee r (compVerts C) = 2 :=
    ite_eq_left ⟨mem_compVerts.mpr rfl,proper⟩
  rw [← fee]
  exact single_le_sum (f := fun D => rootFee r (compVerts D))
    (fun _ _ => by unfold rootFee; split <;> norm_num) (mem_univ C)

/-- The whole lower step through the edge cost is available. -/
theorem root_charge_step (hn : 1 ≤ n) (hc : IsMetric c) (ht : IsKruskal (-c) T)
    (hs : s ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)) (r : Fin n) {e : Label n} (he : e ∈ T) :
    2 * accumulated s (c e) ≤ chargeTotal hc s (roots c r) := by
  have hx : c e ∈ levels c :=
    mem_image.mpr ⟨e, subset_edgeFinset_of_isSpanningTree ht.1 he, rfl⟩
  have htelescope := telescope (levels c) (w := width hc) (hasWidth hc).choose_spec.2
    (accumulated s) (by simp [accumulated]) _ hx
  rw [← htelescope, mul_sum]
  refine sum_le_sum fun t ht' => ?_
  have hj := jump_nn hc hs ht'
  by_cases h : t ≤ c e
  · rw [ite_eq_left h, mul_comm]
    exact mul_le_mul_of_nonneg_left (root_at_edge hn ht r he h) hj
  rw [ite_eq_right h, mul_zero]
  exact mul_nonneg hj (sum_nonneg fun _ _ => by unfold rootFee; split <;> norm_num)

/-- Twice the cumulative price is at least 2/ρ times the edge cost. -/
theorem root_charge_lower (hn : 1 ≤ n) (hc : IsMetric c) (ht : IsKruskal (-c) T)
    (hs : s ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)) (r : Fin n) {e : Label n} (he : e ∈ T) :
    27.59 * c e ≤ chargeTotal hc s (roots c r) := by
  refine le_trans ?_ (root_charge_step hn hc ht hs r he)
  have h := (base_bounds hs (hc.nonneg e)).2
  rw [base_acc] at h
  have nn := accumulated_nn hs (hc.nonneg e)
  norm_num [Column.mu,Column.chi,Column.rho] at h
  linarith only [h,nn]

/-- The sum of the positive tree costs can be used without choosing a peak edge. -/
theorem root_charge_sum (hn : 1 ≤ n) (hc : IsMetric c) (ht : IsKruskal (-c) T)
    (hs : s ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)) (r : Fin n) :
    27.59 * (∑ e ∈ T, c e) ≤
      ((T.filter fun e => 0 < c e).card : ℝ) * chargeTotal hc s (roots c r) := by
  let U := T.filter fun e => 0 < c e
  have h : ∑ e ∈ U, c e = ∑ e ∈ T, c e := by
    refine sum_subset (filter_subset _ _) ?_
    intro e he hu
    exact le_antisymm (le_of_not_gt fun he' => hu (mem_filter.mpr ⟨he,he'⟩)) (hc.nonneg e)
  rw [← h, mul_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun e he => root_charge_lower hn hc ht hs r (mem_filter.mp he).1

theorem root_charge_size (hn : 1 ≤ n) (hc : IsMetric c) (ht : IsKruskal (-c) T)
    (hs : s ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)) (r : Fin n) :
    27.59 * (∑ e ∈ T, c e) ≤ ((n:ℝ)-1) * chargeTotal hc s (roots c r) := by
  have h := sum_le_sum (s := T) (fun e he => root_charge_lower hn hc ht hs r he)
  rwa [← mul_sum, sum_const, nsmul_eq_mul, ht.1.2.1, Nat.cast_sub hn, Nat.cast_one] at h

end Reservations.Grid
