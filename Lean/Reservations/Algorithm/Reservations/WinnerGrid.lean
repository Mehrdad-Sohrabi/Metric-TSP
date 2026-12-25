import Reservations.WinnerClaim
import Reservations.FeeGrid

/-!
# The all-sublist bound on the actual shifted grid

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

def collisionFee (R : Region d) := 2*R.price/9 *
  (0.178*(H.localPlan R).componentFee - 0.534*cellCharge x (Fin.last n) R.P)

theorem collision_claim (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (R : Region d) :
    H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 R.P (H.collisionFee R) := by
  have hnn := cellCharge_nonneg hx (Fin.last n) R.upper.nonempty
  have hs : 0 < R.price := d.positive _
  by_cases h : Fin.last n ∈ R.P
  · have hpay := H.component_le R
    rw [collisionFee,cellCharge,ite_eq_left h,sub_zero]
    rw [cellCharge,ite_eq_left h,sub_zero] at hnn
    exact .inl (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hpay,hnn]))
  have eq : H.regionList.children R.P = (H.localPlan R).candidates := H.tested_eq R h
  have ee : H.collisionFee R = H.regionList.strongFee R.P := by
    rw [collisionFee,cellCharge,ite_eq_right h,RegionList.strongFee,RegionList.fee,eq,H.region_price]
    rfl
  rw [ee]
  refine H.regionList.strong_claim hx R.P (node_region R) μ hμ (H.region_price R ▸ hs) ?_ ?_ ?_
  · change (Column.rho:ℝ) ≤ _
    norm_num [Column.rho]
  · rw [eq]
    exact fun U hu => le_trans (mem_filter.mp hu).2.2.1
      (by norm_num [Incidence.paperPolicy,Column.y])
  · rw [cellCharge,ite_eq_right h] at hnn
    exact hnn

theorem collision_tour (hn : 2 ≤ n) (hc : IsMetric c) :
    TourAt c (3/2 * lpCost c x -
      2/9 * (0.178*H.candidateFee - 0.534*Grid.regionCost hc x (Fin.last n) d.u)) := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn hx
  have rows (P) (_ : P ∈ d.nodes) :
      H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 P (d.atNode H.collisionFee P) := by
    by_cases h : ∃ R : Region d, R.P = P
    · obtain ⟨R,rfl⟩ := h
      rw [atNode_eq]
      exact H.collision_claim μ hμ R
    · exact .inl (by simp [atNode,h])
  have h := H.regionList.benchmark_tour hx (le_refl (0:ℝ)) hn hc le_rfl zero_le_one μ hμ
      (d.atNode H.collisionFee) rows
  rw [atNode_sum] at h
  apply h.mono
  apply sub_le_sub_left
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Grid.regional_le hc hx (Fin.last n) d) (by norm_num : (0:ℝ) ≤ 0.534))
    _) (by norm_num : (0:ℝ) ≤ 2/9)) ?_
  rw [candidateFee,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun R _ => le_of_eq (by unfold collisionFee; ring)

theorem collision_target (hn : 2 ≤ n) (hc : IsMetric c)
    (hm : (Column.margin:ℝ)*lpCost c x ≤
      2/9 * (0.178*H.candidateFee - 0.534*Grid.regionCost hc x (Fin.last n) d.u)) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  apply (H.collision_tour hn hc).mono
  unfold uniform
  linarith

theorem collision_obstruction (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    0.178*H.candidateFee ≤
      9/2*(3/2-tourOpt c) + 0.534*Grid.regionCost hc x (Fin.last n) d.u := by
  have h := tourOpt_le hc (H.collision_tour hn hc)
  rw [unit] at h
  linarith only [h]


theorem zero_claim (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (H : Schedules d hx) : 0 ≤ 3/2-tourOpt c := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn hx
  have h := H.regionList.benchmark_tour hx (le_refl (0:ℝ)) hn hc le_rfl zero_le_one μ hμ
      (fun _ => 0) (fun _ _ => .inl le_rfl)
  simpa [unit] using sub_nonneg.mpr (tourOpt_le hc h)

theorem collision_column (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (Column.cQ:ℝ)*H.candidateFee ≤ (Column.extCost:ℝ)*(3/2-tourOpt c) +
      3*(Column.cQ:ℝ)*Grid.regionCost hc x (Fin.last n) d.u := by
  have hcq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have hprice : (4500:ℝ)*(Column.cQ:ℝ) ≤ 178*(Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (4500:ℚ)*Column.cQ ≤ 178*Column.extCost)
  linarith only [mul_le_mul_of_nonneg_left (H.collision_obstruction hn hc unit) hcq,
    mul_le_mul_of_nonneg_right hprice (H.zero_claim hn hc unit)]

theorem interval_column (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (Column.cQ:ℝ)*(H.QO+H.QX) ≤ (Column.extCost:ℝ)*(3/2-tourOpt c) +
      (Column.cQ:ℝ)*(3*Grid.regionCost hc x (Fin.last n) d.u + H.unpriced + H.tauBill) := by
  have hcq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  linarith only [H.collision_column hn hc unit,mul_le_mul_of_nonneg_left H.intervals hcq]

theorem hard_budget (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hard : 3/2 - tourOpt c < (Column.margin:ℝ)) :
    H.candidateFee < 0.00254 + 3 * Grid.regionCost hc x (Fin.last n) d.u := by
  have hm : (Column.margin:ℝ) < 1/9956 := by norm_num [Column.margin,Column.lower,Column.upper]
  linarith only [H.collision_obstruction hn hc unit,hard,hm]

end Reservations.Bands.Schedules
