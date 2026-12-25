import Reservations.PathSelectedCuts

/-!
# The threshold estimate for simultaneous pressure payments

Credit each interior occurrence its full excess. At each exposed terminal
occurrence credit a fixed threshold. The remaining positive excess is paid
only once per final child, even at articulations.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
open Paths.Global
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U : Piece n}

def activeEnds (J : Finset (Piece n)) :=
  q.vertices (q.circuit J).pool J ∩ q.terminals J

theorem activeEnds_sub (J) : q.activeEnds J ⊆ q.terminals J := inter_subset_right

def layerPayment (s : ℝ) (J : Finset (Piece n)) (U : Piece n) :=
  (if U ∈ (q.circuit J).interior then cutSum x U - 2 else 0) +
  (if U ∈ q.activeEnds J then s else 0)

theorem layer_total (s : ℝ) (hj : J ∈ q.cyclic) :
    (∑ U ∈ q.final, q.layerPayment s J U) =
    (q.circuit J).surplus + s*((q.activeEnds J).card:ℝ) := by
  have h := q.blocks.sub _ (mem_filter.mp hj).1
  have h₁ : (q.circuit J).interior ⊆ q.final :=
    (q.circuit J).in_subset.trans (inter_subset_left.trans h)
  have h₂ : q.activeEnds J ⊆ q.final := (q.activeEnds_sub J).trans (sdiff_subset.trans h)
  rw [show (∑ U ∈ q.final, q.layerPayment s J U) =
      (∑ U ∈ q.final, if U ∈ (q.circuit J).interior then cutSum x U - 2 else 0) +
      ∑ U ∈ q.final, (if U ∈ q.activeEnds J then s else 0) from sum_add_distrib,
    ← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr h₁,inter_eq_right.mpr h₂,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem layer_cover (hx : x ∈ subtourLP n) {s : ℝ} (hs : 0 ≤ s)
    {D : Finset (Finset (Piece n))} (hu : U ∈ q.final) :
    (if U ∈ q.patchSupport D then cutSum x U - 2 else 0) ≤
      max (cutSum x U - 2 - s) 0 + ∑ J ∈ D, q.layerPayment s J U := by
  have he := R.child_excess hx (q.final_sub hu)
  have hn (J) (_ : J ∈ D) : 0 ≤ q.layerPayment s J U :=
    add_nonneg (ite_nonneg he le_rfl) (ite_nonneg hs le_rfl)
  split
  next h =>
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp h
    refine le_trans ?_ (add_le_add le_rfl (single_le_sum hn hj))
    unfold layerPayment
    by_cases ho : U ∈ q.ordinary
    · rw [ite_eq_left (show U ∈ (q.circuit J).interior from mem_inter.mpr ⟨h,ho⟩)]
      exact le_add_of_nonneg_of_le (le_max_right _ _) (le_add_of_nonneg_right (ite_nonneg hs le_rfl))
    have he : U ∈ q.activeEnds J :=
      mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨(mem_filter.mp h).1,ho⟩⟩
    rw [ite_eq_left he,ite_eq_right (show U ∉ (q.circuit J).interior from fun h => ho (mem_inter.mp h).2),zero_add]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  exact add_nonneg (le_max_right _ _) (sum_nonneg hn)

theorem layer_bound (hx : x ∈ subtourLP n) {s : ℝ} (hs : 0 ≤ s)
    {D : Finset (Finset (Piece n))} (hD : D ⊆ q.cyclic) :
    (∑ J ∈ D, (q.netPressure J - s*((q.activeEnds J).card:ℝ))) ≤
      (∑ U ∈ q.final, max (cutSum x U - 2 - s) 0) + topExtra R := by
  have h₁ := q.patch_bound D hx hD
  have h₂ := sum_le_sum (s := q.final) fun U hu => q.layer_cover hx hs (D:=D) hu
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (q.patch_vertices _ hD),
    sum_add_distrib,sum_comm (s:=q.final) (t:=D)] at h₂
  have ht := sum_congr (s₁:=D) rfl fun J hj => q.layer_total s (hD hj)
  rw [ht,sum_add_distrib (s:=D)] at h₂
  rw [sum_sub_distrib]
  linarith only [h₁,h₂]

theorem positive_layer (hx : x ∈ subtourLP n) {s : ℝ} (hs : 0 ≤ s) :
    (∑ J ∈ q.cyclic, max (q.netPressure J - s*((q.activeEnds J).card:ℝ)) 0) ≤
      (∑ U ∈ q.final, max (cutSum x U - 2 - s) 0) + topExtra R := by
  let f := fun J => q.netPressure J - s*((q.activeEnds J).card:ℝ)
  have hp := q.layer_bound hx hs (filter_subset (fun J => 0 ≤ f J) q.cyclic)
  rw [sum_filter] at hp
  refine le_trans (le_of_eq (sum_congr rfl fun J _ => ?_)) hp
  change max (f J) 0 = if 0 ≤ f J then f J else 0
  split
  next h => exact max_eq_left h
  next h => exact max_eq_right (le_of_not_ge h)

theorem positive_zero (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, max (q.netPressure J) 0) ≤
      (∑ U ∈ q.final, (cutSum x U - 2)) + topExtra R := by
  have h := q.positive_layer hx (s:=0) le_rfl
  simp only [zero_mul,sub_zero] at h
  refine h.trans_eq (congrArg (· + topExtra R) (sum_congr rfl fun U hu => ?_))
  exact max_eq_left (R.child_excess hx (q.final_sub hu))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.positive_zero
