import Reservations.SpokeAdvanceFloor

/-! Simultaneous payment of the raw cut saving of §9 and the actual
incidence loss of §11. Each credited piece avoids every clear component
at the corresponding integration price. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
namespace Persistence
variable {U V K : Piece n} {A B : Finset (Piece n)} {O Q : Piece n → Labels n}
  {hc : IsMetric c}
open Grid Column

theorem cap_bound (P : d.Schedules hx) (hc : IsMetric c) {S : Finset ℝ} {w : ℝ → ℝ}
    (refineGrid : P.complete hc ⊆ S)
    (hw : ∀ t ∈ S, 0 ≤ w t)
    (h0 : ∀ t ∈ S, t ≤ 0 → w t = 0)
    (hs : ∀ s ∈ S,
    (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    P.joint hc ≤ ∑ t ∈ S, w t * (P.clearPrice t / 2) := by
  have sub : P.points ⊆ S := subset_union_left.trans refineGrid
  have ge : Grid.levels c ⊆ S :=
    subset_trans (subset_trans subset_union_left subset_union_left) sub
  simp only [← mul_div_assoc,← sum_div,Bands.Schedules.joint,add_max]
  apply max_le
  · rw [add_zero,skippedExcess,← refined_clear P hc refineGrid hs]
    refine div_le_div_of_nonneg_right (sum_le_sum fun t ht => ?_) (by norm_num)
    by_cases hp : 0 < t
    · exact mul_le_mul_of_nonneg_left (P.cleared_all hc hp) (hw _ ht)
    simp only [h0 _ ht (le_of_not_gt hp),zero_mul,le_refl]
  · have h (t) (ht : t ∈ S) :
        w t * ((∑ U ∈ unchanged d hc t, residualCell x U) +
          (truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ))) ≤ w t * P.clearPrice t := by
      by_cases hp : 0 < t
      · exact mul_le_mul_of_nonneg_left (P.cleared_plus hc hp) (hw _ ht)
      simp only [h0 _ ht (le_of_not_gt hp),zero_mul,le_refl]
    have h' := sum_le_sum h
    simp only [mul_add,sum_add_distrib,mul_sub,sum_sub_distrib] at h'
    rw [refined_clear P hc refineGrid hs,integrate_caps hc x d ge hs,P.lost_on sub hs] at h'
    have row : (∑ U ∈ Grid.members c, skipped hc d.u U * residualCell x U) =
        skippedExcess hc x d.u - Ucap hc x d.u := by
      simp only [residualCell,mul_sub,sum_sub_distrib,skippedExcess,Ucap]
    rw [row] at h'
    unfold capBonus
    linarith only [h']


theorem clear_plus (hT : Bands.Greedy L.priorityKey T) (ht : 0 < t)
    (pr : L.PrefixPieces T t A O) {z : ℝ} (paid : z ≤ prefixRent c x t A O)
    (off : ∀ C ∈ L.clear t, ∀ K ∈ A, Disjoint (compVerts C) K) :
    ∃ B Q, L.PrefixPieces T t B Q ∧ L.clearPrice t / 2 + z ≤ prefixRent c x t B Q := by
  let C := ((L.clear t).image compVerts).filter (· ≠ univ)
  have sub : C ⊆ (L.clear t).image compVerts := filter_subset _ _
  have ne (U) (hu : U ∈ C) : U.Nonempty := by
    obtain ⟨D,_,rfl⟩ := mem_image.mp (sub hu)
    exact compVerts_nonempty D
  have price : L.clearPrice t = ∑ U ∈ C, Grid.excess x U := by
    rw [clearPrice,← sum_image (comp_injective c t).injOn]
    refine (sum_subset sub fun U _ hu => ?_).symm
    by_cases h : U = univ
    · simp [Grid.excess,h]
    exact (hu (mem_filter.mpr ⟨by assumption,h⟩)).elim
  have sep : ∀ U ∈ C, ∀ K ∈ A, Disjoint U K := by
    intro U hu
    obtain ⟨D,hD,rfl⟩ := mem_image.mp (sub hu)
    exact off D hD
  obtain ⟨Y,ok,eq⟩ := add_pieces (clear_prefix hT ht sub) pr sep ne
  refine ⟨_,Y,ok,?_⟩
  rw [eq,price]
  exact add_le_add (clear_rent hT ht sub (fun _ hu => (mem_filter.mp hu).2)) paid

theorem integrated_cap (W : Realized L T) (hc : IsMetric c)
    (hT : Bands.Greedy L.priorityKey T)
    (P : Spokes.Partition (Thresholds.events L J)) (D : ℤ → Cell → ℝ)
    (pieces : ∀ t, 0 < t → ∃ B Q, L.PrefixPieces T t B Q ∧
      L.clearPrice t / 2 + Thresholds.credit P D t ≤ prefixRent c x t B Q) :
    Thresholds.worth P D ≤ priceSlack W - L.joint hc := by
  let S := Thresholds.grid P ∪ L.complete hc
  have nns : ∀ t ∈ S, 0 ≤ t := fun t ht =>
    (mem_union.mp ht).elim (Thresholds.grid_nn P hc t) (L.complete_nn hc t)
  have sub : L.complete hc ⊆ S := subset_union_right
  have points : L.points ⊆ S := subset_union_left.trans sub
  obtain ⟨w,hw,h0,hs⟩ := d.weights S nns
  have paid := W.integrated_pieces
    (credit := fun t => L.clearPrice t / 2 + Thresholds.credit P D t)
    points hw h0 hs (fun t _ ht => pieces t ht) hT
  simp only [mul_add,sum_add_distrib] at paid
  rw [Thresholds.layer_total P D subset_union_left hs] at paid
  unfold priceSlack
  linarith only [paid,cap_bound L hc sub hw h0 hs]

end Persistence
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Persistence.integrated_cap
