import Reservations.FeeRegion
import Reservations.ExteriorLedger
import Reservations.ParentSum

/-!
# Charging candidate fees to the ordinary regional budget

These inequalities use only the spanning tree law on a metric subtour
point and the given removal schedules. They apply to every shifted grid.
The root charge absorbs all candidates skipped at that root.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {R : Region d} {A B : Piece (n+1)} (H : Schedules d hx)

theorem component_le (R : Region d) : (H.localPlan R).componentFee ≤ cutSum x R.P := by
  let S := (H.localPlan R).candidates
  have hv (U) (hu : U ∈ S) : U ∈ R.children := (H.localPlan R).final_sub (mem_filter.mp hu).1
  have hs (U) (hu : U ∈ S) : U ⊆ R.P := (R.mem_children.mp (hv U hu)).2
  have hsep : (↑S : Set (Piece (n+1))).PairwiseDisjoint (outer R.P) :=
    fun U hu V hu' ne => outer_apart (hs U hu) (R.children_disjoint (hv U hu) (hv V hu') ne)
  have hsub : S.biUnion (outer R.P) ⊆ cutEdges R.P := by
    intro f hf
    obtain ⟨V,hu,hf⟩ := mem_biUnion.mp hf
    exact outer_in_cut (hs V hu) hf
  refine le_trans (b := ∑ V ∈ S, ∑ f ∈ outer R.P V, x f) (sum_le_sum fun U hu => ?_) ?_
  · rw [outer_weight x (hs U hu)]
    exact min_le_left _ _
  · rw [← sum_biUnion hsep]
    exact sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => hx.1 f

def linearFee (R : Region d) := 2*R.price/9 *
  (0.0979*(H.localPlan R).componentFee - 0.365*cellCharge x (Fin.last n) R.P)

theorem linear_claim (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (R : Region d) :
    H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 R.P (H.linearFee R) := by
  have hnn := cellCharge_nonneg hx (Fin.last n) R.upper.nonempty
  have hs : 0 < R.price := d.positive _
  by_cases h : Fin.last n ∈ R.P
  · have hpay := H.component_le R
    rw [linearFee,cellCharge,if_pos h,sub_zero]
    rw [cellCharge,if_pos h,sub_zero] at hnn
    exact .inl (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hpay,hnn]))
  have eq : H.regionList.children R.P = (H.localPlan R).candidates := H.tested_eq R h
  have ee : H.linearFee R = H.regionList.feeBound R.P := by
    rw [linearFee,cellCharge,if_neg h,RegionList.feeBound,RegionList.fee,eq,H.region_price]
    rfl
  rw [ee]
  refine H.regionList.fee_claim hx R.P (node_region R) μ hμ (H.region_price R ▸ hs) ?_ ?_ ?_
  · change (Column.rho:ℝ) ≤ _
    norm_num [Column.rho]
  · rw [eq]
    exact fun U hu => le_trans (mem_filter.mp hu).2.2.1
      (by norm_num [Incidence.paperPolicy,Column.y])
  · rw [cellCharge,if_neg h] at hnn
    exact hnn

theorem fee_tour (hn : 2 ≤ n) (hc : IsMetric c) :
    TourAt c (3/2 * lpCost c x -
      2/9 * (0.0979*H.candidateFee - 0.365*Grid.regionCost hc x (Fin.last n) d.u)) := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn hx
  have rows (P) (_ : P ∈ d.nodes) :
      H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 P (d.atNode H.linearFee P) := by
    by_cases h : ∃ R : Region d, R.P = P
    · obtain ⟨R,rfl⟩ := h
      rw [atNode_eq]
      exact H.linear_claim μ hμ R
    · exact .inl (by simp [atNode,h])
  have h := H.regionList.benchmark_tour hx (le_refl (0:ℝ)) hn hc le_rfl zero_le_one μ hμ
      (d.atNode H.linearFee) rows
  rw [atNode_sum] at h
  apply h.mono
  apply sub_le_sub_left
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Grid.regional_le hc hx (Fin.last n) d) (by norm_num : (0:ℝ) ≤ 0.365))
    _) (by norm_num : (0:ℝ) ≤ 2/9)) ?_
  rw [candidateFee,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun R _ => le_of_eq (by unfold linearFee; ring)

theorem fee_target (hn : 2 ≤ n) (hc : IsMetric c)
    (hm : (Column.margin:ℝ)*lpCost c x ≤
      2/9 * (0.0979*H.candidateFee - 0.365*Grid.regionCost hc x (Fin.last n) d.u)) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  apply (H.fee_tour hn hc).mono
  unfold uniform
  linarith

theorem fee_obstruction (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    0.0979*H.candidateFee ≤
      9/2*(3/2-tourOpt c) + 0.365*Grid.regionCost hc x (Fin.last n) d.u := by
  have h := tourOpt_le hc (H.fee_tour hn hc)
  rw [unit] at h
  linarith only [h]

end Reservations.Bands.Schedules
