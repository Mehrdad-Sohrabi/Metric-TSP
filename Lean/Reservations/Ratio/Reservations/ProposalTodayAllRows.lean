import Reservations.ProposalTodayTable

noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

theorem surviving_rows :
    headData = (Sites.headRows.take 76).map (fun z => (z.hi,z.K)) := by decide +kernel

theorem surviving_member {r q : ℚ} (h : (r,q) ∈ headData) :
    ∃ z ∈ Sites.headRows, z.hi = r ∧ z.K = q := by
  rw [surviving_rows,List.mem_map] at h
  obtain ⟨z,hz,eq⟩ := h
  exact ⟨z,List.mem_of_mem_take hz,Prod.mk.inj eq⟩

theorem all_bounds {z : Sites.HeadRow} (h : z ∈ Sites.headRows) {e : ℝ} (hn : 0 ≤ e)
    (he : e ≤ z.hi) :
    0 < (z.K:ℝ) ∧ e ≤ 0.24 ∧ ∃ d, Slope e d ∧ Bounds e z.K d := by
  have test := List.all_eq_true.mp prices_checked z h
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at test
  have hz := checks_bounds test.1.2
  rw [Rat.cast_zero] at hz
  have hi : (z.hi:ℝ) ≤ 0.24 := ((Rat.cast_le (K:=ℝ)).mpr test.1.1.2).trans_eq (by norm_num)
  refine ⟨Rat.cast_pos.mpr test.1.1.1,he.trans hi,(slope z.hi:ℝ),?_,
    hz.interval (checks_bounds test.2) hn he⟩
  unfold slope
  split
  next h => exact .inl ⟨by norm_num, he.trans (((Rat.cast_le (K:=ℝ)).mpr h).trans_eq (by norm_num))⟩
  exact .inr (by norm_num)

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.all_bounds
