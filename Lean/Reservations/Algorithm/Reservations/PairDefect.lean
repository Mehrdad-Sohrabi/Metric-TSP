import Reservations.PairIntegral

/-!
# Exact recovery of the uH term
At each grid price, the ordered greedy tree and any minimum spanning
tree have identical prefix ranks. Thus the accumulated price, which is
constant on each band, has exactly the same total on both trees.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {K T : Labels n}

theorem band_down (j : ℤ) : Down P.priorityKey (d.F j) := by
  refine ⟨low_subset _ _,fun e he f hf h => mem_filter.mpr ⟨hf,d.band_lt.mp ?_⟩⟩
  have h' := (P.priority_le.mp h).elim (fun h => h.le) (fun h => h.1.le)
  exact h'.trans_lt (d.band_lt.mpr (mem_filter.mp he).2)

theorem prefix_rank (hT : Greedy P.priorityKey T) (hK : IsKruskal (-c) K) (j : ℤ) :
    (T ∩ d.F j).card = (K ∩ d.F j).card := by
  have hedge := subset_edgeFinset_of_isSpanningTree hT.tree
  have hc := card_add_numComp_of_isAcyclic (inter_subset_left.trans hedge)
    (isAcyclic_of_subset (show T ∩ d.F j ⊆ T from inter_subset_left)
      (isAcyclic_edgeGraph_of_isSpanningTree hT.tree))
  rw [numComp_eq_of_reachable_eq (hT.prefix_reach _ (P.band_down j))] at hc
  have h' := congrArg (Nat.cast : ℕ → ℝ) hc
  rw [Nat.cast_add] at h'
  have h'' : ((T ∩ d.F j).card : ℝ) = (K ∩ d.F j).card := by
    rw [F,low_rank hK]
    change ((T ∩ d.F j).card : ℝ) + numComp (d.F j) = n at h'
    unfold F at h'
    linarith only [h']
  exact_mod_cast h''

theorem band_count (hT : Greedy P.priorityKey T) (hK : IsKruskal (-c) K)
    (e : Label n) :
    (T.filter (fun f => d.band e ≤ d.band f)).card =
    (K.filter (fun f => d.band e ≤ d.band f)).card := by
  have hs := hT.tree.2.1.trans hK.1.2.1.symm
  by_cases he : 0 < c e
  · rw [band.eq_def d e,ite_eq_left he]
    let j := d.index e
    have hfilter (A : Labels n) (hA : A ⊆ edgeFinset n) :
        A.filter (fun f => ¬ d.s j ≤ d.band f) = A ∩ d.F j := by
      ext f
      rw [mem_filter,not_le,d.band_lt,mem_inter]
      exact ⟨fun h => ⟨h.1,mem_filter.mpr ⟨hA h.1,h.2⟩⟩,fun h => ⟨h.1,(mem_filter.mp h.2).2⟩⟩
    have h₁ := card_filter_add_card_filter_not (s := T) (fun f => d.s j ≤ d.band f)
    have h₂ := card_filter_add_card_filter_not (s := K) (fun f => d.s j ≤ d.band f)
    rw [hfilter T (subset_edgeFinset_of_isSpanningTree hT.tree),P.prefix_rank hT hK j,hs] at h₁
    rw [hfilter K (subset_edgeFinset_of_isSpanningTree hK.1)] at h₂
    exact Nat.add_right_cancel (h₁.trans h₂.symm)
  · rw [band.eq_def d e,ite_eq_right he]
    have h (A : Labels n) : A.filter (fun f => 0 ≤ d.band f) = A := by
      refine filter_true_of_mem fun f _ => ?_
      unfold band
      split
      · exact (d.positive _).le
      · exact le_rfl
    rw [h,h,hs]

theorem cumulative_eq_tree (hc : IsMetric c)
    (hT : Greedy P.priorityKey T) (hK : IsKruskal (-c) K) :
    (∑ e ∈ T, d.cumulative (c e)) = ∑ e ∈ K, d.cumulative (c e) := by
  let S := (edgeFinset n).image d.band
  have hS : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    obtain ⟨e,_,rfl⟩ := mem_image.mp ht
    rw [← d.base_band hc]
    exact d.base_nonneg (hc.nonneg e)
  obtain ⟨w,-,hs⟩ := finite_layers S hS
  have price (A : Labels n) (hA : A ⊆ edgeFinset n) :
      (∑ e ∈ A, d.cumulative (c e)) =
      (∑ t ∈ S, w t * ((A.filter (fun e => t ≤ d.band e)).card : ℝ)) / (1 - 1/(Column.mu:ℝ)) := by
    have hh := layer_sum (c := d.band) (E := A) hs
      (fun e h => mem_image_of_mem _ (hA h)) (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    simp_rw [hh,d.cumulative_eq,d.base_band hc,← sum_div]
  rw [price _ (subset_edgeFinset_of_isSpanningTree hT.tree),
      price _ (subset_edgeFinset_of_isSpanningTree hK.1)]
  congr 1
  apply sum_congr rfl
  intro t ht
  obtain ⟨e,_,rfl⟩ := mem_image.mp ht
  rw [P.band_count hT hK]

end Reservations.Bands.Schedules
