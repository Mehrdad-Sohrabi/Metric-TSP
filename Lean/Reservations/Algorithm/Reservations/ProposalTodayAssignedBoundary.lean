import Reservations.ProposalTodayAssignedDrop

/-! # Assigned I at the multiplier switch, split by the smaller argument -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
variable {l e q c η f A B u m : ℝ} (D : Model l e q c η f A B)
include D

theorem Model.first_tip (hm : e/2 < m) (hu : m ≤ 0.15) :
    Budget (scale q e*c) e m (cut l) (lower e 0 m (cut l)) := by
  have tip : Good 1 (scale q e*c*1) (lower e 0 0.15 (cut l)) A 0.15 (1-cut l-e/2) := by
    unfold scale retention cut lower
    convert D.c1 using 1 <;> ring
  have h0 := D.nn
  have h1 := D.lo
  have h2 := D.hi
  have h3 := D.start
  have h4 := D.step
  refine shrink (x:=0.5) (y:=0.5) tip (mul_pos D.scale_pos D.cost.1) h0 hm hu ?_ D.short
    ?_ ?_ (by norm_num) ?_
  · unfold cut; linarith
  · unfold lower cut; linarith
  · apply ordinary_drop _ hu
    all_goals unfold cut at * <;> linarith
  intro z _ _
  linarith only [sq_nonneg z]

theorem Model.mid_tip (hm : e/2 < m) (hl : 0.15 ≤ m) (hu : m ≤ mid l e f) :
    Budget (scale q e*c) e m (cut l) (lower e (1/4) m (cut l)) := by
  have tip : Good 1 (scale q e*c*1) (lower e (1/4) (mid l e f) (cut l)) B (mid l e f)
      (1-cut l-e/2) := by
    unfold scale retention lower mid peak cut
    convert D.c2 using 1 <;> ring
  have h0 := D.nn
  have h1 := D.lo
  have h2 := D.hi
  have h3 := D.start
  have h4 := D.step
  have h5 := D.mid_range.2.1
  refine shrink (x:=0.63) (y:=0.34) tip (mul_pos D.scale_pos D.cost.1) h0 hm hu ?_ D.middle
    ?_ ?_ (by norm_num) ?_
  · unfold cut; linarith
  · unfold lower cut; linarith
  · exact moderate_drop hl hu h5 (by unfold cut;linarith) tip.M1
  intro z hz _
  linarith only [sq_nonneg z,hz]

theorem Model.high_tip (hm : e/2 < m) (hl : 0.25 ≤ m) (hu : m ≤ peak l e) :
    Budget (scale q e*c) e m (cut l) (lower e (rate f) m (cut l)) := by
  have tip : Good 1 (scale q e*c*η) (lower e (rate f) (peak l e) (cut l)) 1 (peak l e)
      (1-cut l-e/2) := by
    unfold scale retention lower peak cut rate
    convert D.b6 using 1 <;> ring
  have h0 := D.nn
  have h1 := D.lo
  have h2 := D.hi
  have h3 := D.start
  have h4 := D.step
  have h5 : peak l e ≤ 1-cut l-e/2 := by unfold peak cut;linarith
  have h6 : 1*(peak l e-e/2) ≤ cut l-e := by unfold peak;linarith
  have h7 := mul_le_mul_of_nonneg_right D.rate_ge h0
  have h8 := ordinary_drop (show 0 ≤ m by linarith) hu h5 tip.M1
    (show 1-m ≤ 2*0.375 by linarith)
  rcases D.wide with rfl | ⟨rfl,high⟩
  · refine shrink (x:=0.74) tip (mul_pos D.scale_pos D.cost.1) h0 hm hu h5 h6
      ?_ h8 (by norm_num) ?_
    · unfold lower peak cut; linarith
    intro z _ _
    linarith only [sq_nonneg (37*z-9)]
  refine shrink (x:=0.625) tip (mul_pos D.scale_pos D.cost.1) h0 hm hu h5 h6
    ?_ h8 (by norm_num) ?_
  · unfold lower peak cut; linarith
  intro z _ _
  linarith only [sq_nonneg z]

theorem Model.tip (hm : e/2 < m) (hu : m ≤ peak l e) :
    Budget (scale q e*c) e m (cut l) (lower e (weight m) m (cut l)) := by
  unfold weight
  split_ifs with h1 h2
  · exact D.first_tip hm h1.le
  · apply D.mid_tip hm (not_lt.mp h1)
    rcases D.cap with ⟨hf,_⟩|⟨hf,_⟩ <;> rw [mid,hf] <;> linarith
  apply Good.increase (D.high_tip hm (not_lt.mp h2) hu) (sub_pos.mpr hm)
  have h1 : rate f ≤ 1/3 := by
    rcases D.cap with ⟨hf,_⟩|⟨hf,_⟩ <;> norm_num [rate,hf]
  unfold lower
  linarith only [mul_le_mul_of_nonneg_right h1 D.nn]

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Model.tip
