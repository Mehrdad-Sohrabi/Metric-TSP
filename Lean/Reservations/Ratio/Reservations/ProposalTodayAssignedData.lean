import Reservations.ProposalTodayAssignedModel
import Reservations.ProposalTodayAssignedTable

/-! # Constructing the interpolation data from the common partition -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000

def geometry (z : Sites.HeadRow) := decide (
    0 < z.assigned ∧ 0 ≤ z.lo ∧ z.hi ≤ 0.24 ∧ z.hi ≤ z.lo+0.01 ∧
    ((flag z.lo = 0 ∧ 0.25 ≤ (0.845-z.lo)/2-z.hi/2) ∨
      (flag z.lo = 1 ∧ (0.845-z.lo)/2-z.lo/2 ≤ 0.25)))

theorem geometry_check : Sites.headRows.all geometry = true := by decide +kernel

theorem data {z : Sites.HeadRow} {e : ℝ} (hz : z ∈ Sites.headRows)
    (hl : (z.lo:ℝ) ≤ e) (he : e ≤ (z.hi:ℝ)) :
    Model z.lo e (Column.K/z.assigned : ℚ) (C z.lo) (eta z.lo)
      (flag z.lo) (loRatio z.lo) (hiRatio z.lo z.hi) := by
  obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp prices_checked z hz)
  have P := (checked low).interval (checked high) hl he
  have r := of_decide_eq_true (List.all_eq_true.mp geometry_check z hz)
  have hn : 0 ≤ (z.lo:ℝ) := Rat.cast_nonneg.mpr r.2.1
  have hhi : (z.hi:ℝ) ≤ 0.24 := ((Rat.cast_le (K:=ℝ)).mpr r.2.2.1).trans_eq (by norm_num)
  have hu := he.trans hhi
  have hh := hl.trans he
  have step := (Rat.cast_le (K:=ℝ)).mpr r.2.2.2.1
  push_cast at step
  refine ⟨P,hn,hu,hl,he.trans step,Rat.cast_pos.mpr (div_pos
    (by norm_num [Column.K]) r.1),?_,?_,?_,?_,?_⟩
  · unfold C
    split
    · exact .inl (by norm_num)
    next h => exact .inr ⟨by norm_num, (show (0.12:ℝ) = ((0.12:ℚ):ℝ) by norm_num).trans_le
      (Rat.cast_le.mpr (not_lt.mp h))⟩
  · unfold eta
    split
    · exact .inl (by norm_num)
    next h => exact .inr ⟨by norm_num, (show (0.06:ℝ) = ((0.06:ℚ):ℝ) by norm_num).trans_le
      (Rat.cast_le.mpr (not_lt.mp h))⟩
  · rcases r.2.2.2.2 with ⟨hf,hc⟩|⟨hf,hc⟩
    · have h := (Rat.cast_le (K:=ℝ)).mpr hc
      push_cast at h
      exact .inl ⟨by rw [hf,Rat.cast_zero],by unfold peak cut; linarith⟩
    have h := (Rat.cast_le (K:=ℝ)).mpr hc
    push_cast at h
    exact .inr ⟨by rw [hf,Rat.cast_one],by unfold peak cut;linarith⟩
  · unfold loRatio cut
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 0.245-(z.lo:ℝ) by linarith)]
  unfold hiRatio mid flag
  split
  · push_cast
    simp only [zero_mul,add_zero]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    unfold cut
    linarith only [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 0.155+(z.lo:ℝ) by linarith)]
  push_cast
  unfold peak
  linarith

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.data
