import Reservations.ProposalTodayAssignedBoundary

/-! # Zero-reserve estimates on both sides of the assignment break -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
set_option maxHeartbeats 7000000
set_option maxRecDepth 13000
variable {l e q c η f A B u m w p b M : ℝ}

theorem undo (G : Good 1 (p*η) w b m M) (hp : 0 < p) (he : η ≤ 1) :
    Good 1 p w b m M := by
  have hh : 0 < h m + h M := by
    by_contra! contra
    exact (zero_lt_one.trans_le G.bound).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (mul_pos G.p0 G.w0) G.b0).le contra)
  exact ⟨hp,G.w0,G.b0,G.m1,G.M1,G.bound.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hp.le he) G.w0.le) G.b0.le) hh.le)⟩

variable (D : Model l e q c η f A B)
include D

theorem Model.switch :
    Good 1 (scale q e*c) (first e (rate f) (cut l)) 1 (peak l e) (1-peak l e-e) := by
  apply undo (η:=η) _ (mul_pos D.scale_pos D.cost.1) D.discount.2
  unfold scale first peak cut retention rate
  convert D.b6 using 1 <;> ring

theorem Model.zero_left (hm : e/2 < m) (hi : m ≤ peak l e) :
    Good 1 (scale q e*c) (first e (weight m) (m+e/2)) 1 m (1-m-e) := by
  rcases lt_or_ge m 0.15 with h1|h1
  · rw [weight,ite_eq_left h1]
    obtain ⟨t,ht,hu,rfl⟩ := weights hm.le h1.le
    unfold scale retention first
    convert D.b1.mix D.b2 zero_lt_one ht hu using 1 <;> ring
  rw [weight,ite_eq_right h1.not_gt]
  rcases le_or_gt m (mid l e f) with hl|hl
  · refine Good.increase (w:=first e (1/4) (m+e/2)) ?_ zero_lt_one ?_
    · obtain ⟨t,ht,hu,rfl⟩ := weights h1 hl
      unfold scale retention first mid peak cut
      convert D.b3.mix D.b4 zero_lt_one ht hu using 1 <;> ring
    unfold first
    split <;> linarith only [D.nn]
  have h2 : 0.25 ≤ m := by
    rcases D.cap with ⟨hf,_⟩|⟨hf,_⟩ <;> rw [mid,hf] at hl <;> linarith
  rw [ite_eq_right h2.not_gt]
  refine Good.increase (w:=first e (rate f) (m+e/2)) ?_ zero_lt_one ?_
  · obtain ⟨t,ht,hu,rfl⟩ := weights hl.le hi
    have hs := D.switch
    unfold scale retention first mid peak cut rate at *
    convert D.b5.mix hs zero_lt_one ht hu using 1 <;> ring
  have h3 : rate f ≤ 1/3 := by
    rcases D.cap with ⟨hf,_⟩|⟨hf,_⟩ <;> norm_num [rate,hf]
  unfold first
  linarith only [mul_le_mul_of_nonneg_right h3 D.nn]

theorem Model.zero_right (hm : peak l e ≤ m) (hi : m+e/2 ≤ 1/2) :
    Good 1 (scale q e*c) (first e (weight m) (m+e/2))
        (mult l (m+e/2)) m (1-m-e) := by
  refine Good.increase (w:=first e (rate f) (m+e/2)) ?_ zero_lt_one ?_
  · rw [D.mult_after (u:=m+e/2) (by unfold peak at hm;linarith)]
    obtain ⟨t,ht,hu,rfl⟩ := weights hm (show m ≤ 0.5-e/2 by linarith)
    have eq : (2*((1-t)*peak l e+t*(0.5-e/2)+e/2)-2.5*l)/den l =
        (1-t)*1+t*((1-2.5*l)/den l) := by
      have pos := D.pt.ne'
      field_simp
      unfold peak cut den
      ring
    rw [eq]
    have hs := D.switch
    unfold scale retention first peak cut rate at hs
    unfold scale retention first peak cut rate den
    convert hs.mix D.b7 zero_lt_one ht hu using 1 <;> ring
  unfold first
  linarith only [mul_le_mul_of_nonneg_right (D.limit hm) D.nn]

theorem Model.before (hm : e/2 < m) (hu : m+e/2 ≤ u) (hi : u ≤ cut l) :
    Budget (scale q e*c) e m u (lower e (weight m) m u) := by
  have hi' : m ≤ peak l e := by unfold peak;linarith
  have L : Budget (scale q e*c) e m (m+e/2) (lower e (weight m) m (m+e/2)) := by
    unfold Budget
    apply Good.lift (b:=1) _ (by linarith) (by linarith)
    have h := D.zero_left hm hi'
    unfold first at h
    unfold lower
    convert h using 1 <;> ring
  have R := D.tip hm hi'
  unfold Budget lower at L R ⊢
  obtain ⟨t,ht,ht',rfl⟩ := weights hu hi
  convert L.mix R (sub_pos.mpr hm) ht ht' using 1 <;> ring

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Model.before
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Model.zero_right
