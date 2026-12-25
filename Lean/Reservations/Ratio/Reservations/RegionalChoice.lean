import Reservations.TightGrid
import Reservations.SiteSum

/-!
# Selecting a regional comparison without any matrix hypotheses

Every regional payment may be increased to the larger of the direct
child test and the uniform fee comparison. The selection is made before
the tree is sampled and uses only the LP and the schedule. Its sum
supplies the exterior variable in the common-link reduction.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exterior.Exchange Exterior.Trees Exterior.Trees.RegionList
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

def regionalScore (R : Region d) :=
  max 0 (max (H.awardByPrice R) (H.regionList.test R.P))

def directScore := ∑ R : Region d, H.regionalScore R

def localDebit (R : Region d) := (Column.cQ:ℝ)*R.price*(H.localPlan R).componentFee -
  (Column.extCost:ℝ)*H.regionalScore R

def directDebit := ∑ R : Region d, H.localDebit R

theorem score_nonnegative : 0 ≤ H.directScore := sum_nonneg fun _ _ => le_max_left _ _

theorem direct_row (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (R : Region d) :
    H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 R.P (H.regionalScore R) := by
  unfold regionalScore
  rw [max_def]
  split
  · rw [max_def]
    split
    · exact H.regionList.direct_claim hx R.P (node_region _) μ hμ
    · exact H.adjusted_claim μ hμ R
  · exact .inl le_rfl

theorem direct_tour (hn : 2 ≤ n) (hc : IsMetric c) :
    TourAt c (3/2 * lpCost c x - H.directScore) := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn hx
  have rows (P) (_ : P ∈ d.nodes) :
      H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 P (d.atNode H.regionalScore P) := by
    by_cases h : ∃ R : Region d, R.P = P
    · obtain ⟨R,rfl⟩ := h
      rw [atNode_eq]
      exact H.direct_row μ hμ R
    · exact .inl (by simp [atNode,h])
  have h := H.regionList.benchmark_tour hx (le_refl (0:ℝ)) hn hc le_rfl zero_le_one μ hμ
      (d.atNode H.regionalScore) rows
  rw [atNode_sum] at h
  exact h

theorem direct_target (hn : 2 ≤ n) (hc : IsMetric c)
    (hm : (Column.margin:ℝ)*lpCost c x ≤ H.directScore) : DraftTour c x := by
  apply strict_of_uniform hc hx
  apply (H.direct_tour hn hc).mono
  unfold uniform
  linarith

theorem score_bound (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    H.directScore ≤ 3/2-tourOpt c := by
  have h := tourOpt_le hc (H.direct_tour hn hc)
  rw [unit] at h
  linarith only [h]

theorem direct_ledger (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    H.directScore ≤ 3/2-tourOpt c + (Column.precision:ℝ) +
      (Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u := by
  have hp : 0 ≤ (Column.precision:ℝ) := by norm_num [Column.precision]
  have hm : 0 ≤ (Collection.extMultiplier:ℝ) := by
    norm_num [Collection.extMultiplier,Column.delta,Column.theta]
  linarith only [H.score_bound hn hc unit,hp,mul_nonneg hm (Grid.missing_nn hc hx d)]

theorem debit_eq : H.directDebit = (Column.cQ:ℝ)*H.candidateFee -
    (Column.extCost:ℝ)*H.directScore := by
  rw [directDebit,candidateFee,directScore,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold localDebit; ring

theorem debit_local (R : Region d) :
    H.localDebit R ≤ (Column.cQ:ℝ)*R.price*(cutPrice (Grid.excess x R.P) +
      1.005*Grid.rootFee (Fin.last n) R.P) := by
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have he : (4500:ℝ)*(Column.cQ:ℝ) ≤ 178*(Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (4500:ℚ)*Column.cQ ≤ 178*Column.extCost)
  have hn : 0 ≤ H.regionalScore R := le_max_left _ _
  have h : H.awardByPrice R ≤ H.regionalScore R :=
    (le_max_left _ _).trans (le_max_right _ _)
  unfold awardByPrice at h
  unfold localDebit
  linarith only [mul_le_mul_of_nonneg_left h hq,mul_le_mul_of_nonneg_right he hn]

theorem debit_bound (hc : IsMetric c) :
    H.directDebit ≤ (Column.cQ:ℝ)*nonmixedBill d hc := by
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have h := mul_le_mul_of_nonneg_left (Grid.sum_rootFee hc (Fin.last n) d)
    (by norm_num : (0:ℝ) ≤ 1.005)
  refine le_trans (sum_le_sum (s := univ) (fun R _ => H.debit_local R)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right h (cutBill d)) hq)
  rw [cutBill,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun R _ => le_of_eq (by ring)

end Reservations.Bands.Schedules
