import Reservations.ScheduledTariff

/-!
# Nonmixed exterior comparison on the shifted grid

All parent excesses use the actual nonmixed prices. The amount charged
at a proper root region is at most four per level. Only dense positive
requests can require an additional singleton inequality.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score

theorem bill_nn {e : ℝ} (he : 0 ≤ e) : 0 ≤ phiBill e := by
  have hn : 0 ≤ φ*e := mul_nonneg (by norm_num [φ]) he
  by_cases h : e ≤ 0.020
  · exact (div_nonneg he (by norm_num)).trans (bill_half he h)
  rw [phiBill,ite_eq_right h]
  split
  · exact hn
  split
  · exact hn.trans (le_max_left _ _)
  split
  · exact hn.trans (le_max_left _ _)
  linarith

theorem bill_full {e : ℝ} (he : 2 ≤ e) : phiBill e = 2+e := by
  have hy : (Column.y:ℝ) < e := by norm_num [Column.y]; linarith
  rw [phiBill,ite_eq_right (by linarith : ¬e ≤ 0.020),ite_eq_right (not_le_of_gt hy),
    ite_eq_right (by linarith : ¬e ≤ 1),ite_eq_right (not_lt_of_ge he)]

end Reservations.Exterior.Controls.Region

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- Regional charge for the nonmixed comparison in Section 5.7 (`ext:regional`),
including the child deduction in equation (5.9) (`ext:toll`). -/
def paperBill (R : Region d) := phiBill (Grid.excess x R.P) + H.childToll false R

/-- Price-weighted sum of the regional charges used for equation (5.12) (`ext:sum`). -/
def paperTotal := ∑ R : Region d, R.price*H.paperBill R

theorem untested (R : Region d) (h : ¬ eligibleRegion R) :
    (H.localPlan R).componentFee ≤ H.paperBill R + 2*Grid.rootFee (Fin.last n) R.P := by
  have hpay := H.component_le R
  rw [paperBill,childToll,ite_eq_right h,add_zero]
  by_cases hu : R.P = univ
  · have h0 : cutSum x univ = 0 := by
      have hem : cutEdges (univ : Finset (Fin (n+1))) = ∅ := by
        ext e; induction e using Sym2.inductionOn with
        | _ u v => simp [mem_cutEdges_pair]
      simp [cutSum,hem]
    rw [hu,h0] at hpay
    simpa [hu,Grid.excess,Grid.rootFee,phiBill_at_zero] using hpay
  have hh : 0 ≤ Grid.excess x R.P := by
    rw [Grid.excess,ite_eq_right hu]
    exact sub_nonneg.mpr (hx.2.2 _ R.upper.nonempty hu)
  have he : 2+Grid.excess x R.P = cutSum x R.P := by
    rw [Grid.excess,ite_eq_right hu]
    ring
  by_cases ha : 2 ≤ Grid.excess x R.P
  · rw [bill_full ha,he]
    exact hpay.trans (le_add_of_nonneg_right
      (by unfold Grid.rootFee; split <;> norm_num))
  have hr : Fin.last n ∈ R.P := by
    by_contra ho
    exact h ⟨ho,lt_of_not_ge ha⟩
  rw [Grid.rootFee,ite_eq_left (show Fin.last n ∈ R.P ∧ R.P ≠ univ from ⟨hr,hu⟩)]
  linarith only [he,bill_nn hh,ha,hpay]

theorem ledger_local (R : Region d) :
    (Column.cQ:ℝ)*(R.price*(H.localPlan R).componentFee) ≤
      (Column.extCost:ℝ)*H.plainAward R +
      (Column.cQ:ℝ)*(R.price*H.paperBill R + 2*(R.price*Grid.rootFee (Fin.last n) R.P)) := by
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have hs : 0 < R.price := d.positive _
  by_cases h : eligibleRegion R
  · have hext : 0 < (Column.extCost:ℝ) := by
      exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
    rw [plainAward,ite_eq_left h,Grid.rootFee,ite_eq_right (fun hv => h.1 hv.1),paperBill]
    exact le_of_eq (by field_simp; ring)
  · rw [plainAward,ite_eq_right h,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (H.untested R h) hs.le).trans_eq (by ring)) hq

theorem ledger_total (hc : IsMetric c) :
    (Column.cQ:ℝ)*H.candidateFee ≤ (Column.extCost:ℝ)*H.plainScore +
      (Column.cQ:ℝ)*(H.paperTotal + 2*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n))) := by
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have hr := mul_le_mul_of_nonneg_left (Grid.sum_rootFee hc (Fin.last n) d)
    (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hr H.paperTotal) hq) _)
  rw [candidateFee,plainScore,paperTotal,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    mul_sum,← sum_add_distrib]
  exact sum_le_sum fun R _ => H.ledger_local R

theorem nonmixed_ledger (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (test : H.NeededTest ν) :
    (Column.cQ:ℝ)*H.candidateFee ≤ (Column.extCost:ℝ)*(3/2-tourOpt c + Column.precision +
      (Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u) +
      (Column.cQ:ℝ)*(H.paperTotal + 2*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n))) := by
  have h := H.exterior_ledger hn hc unit (H.nonmixed_priced ν hν test)
  exact (H.ledger_total hc).trans (add_le_add_left (mul_le_mul_of_nonneg_left h
    (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.extCost) : 0 ≤ (Column.extCost:ℝ))) _)

end Reservations.Bands.Schedules
