import Reservations.ProposalTodayAssignedModel
/-! # Assigned Y estimates on both sides of the multiplier switch -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
set_option maxHeartbeats 8000000
set_option maxRecDepth 13000
variable {l e q c η f A B u T : ℝ} (D : Model l e q c η f A B)
include D

theorem Model.baseY (hu : e < u) (hi : u ≤ 1/2) :
    Good 1 (scale q e) (first e (weight u) u) (mult l u) u (max (u+e/2) (1-2*u)) := by
  have h₀ : 0.25 ≤ 1/3-e/6 := by linarith only [D.hi]
  have ha : 1/3-e/6 ≤ cut l := by unfold cut;linarith only [D.hi,D.start]
  unfold scale first retention
  rcases lt_or_ge u 0.15 with h1|h1
  · have hm : u ≤ 1/3-e/6 := by linarith
    rw [weight,ite_eq_left h1,max_eq_right (by linarith),D.mult_before (hm.trans ha)]
    obtain ⟨t,ht,hu',rfl⟩ := weights hu.le h1.le
    convert D.y1.mix D.y2 zero_lt_one ht hu' using 1 <;> ring
  rcases lt_or_ge u 0.25 with h2|h2
  · rw [weight,ite_eq_right h1.not_gt,ite_eq_left h2,max_eq_right (by linarith),
      D.mult_before (h2.le.trans (h₀.trans ha))]
    obtain ⟨t,ht,hu',rfl⟩ := weights h1 h2.le
    convert D.y3.mix D.y4 zero_lt_one ht hu' using 1 <;> ring
  rw [weight,ite_eq_right h1.not_gt,ite_eq_right h2.not_gt]
  rcases le_or_gt u (1/3-e/6) with h3|h3
  · rw [max_eq_right (by linarith),D.mult_before (h3.trans ha)]
    obtain ⟨t,ht,hu',rfl⟩ := weights h2 h3
    convert D.y5.mix D.y6 zero_lt_one ht hu' using 1 <;> ring
  rw [max_eq_left (by linarith)]
  rcases le_or_gt u (cut l) with h4|h4
  · rw [D.mult_before h4]
    obtain ⟨t,ht,hu',rfl⟩ := weights h3.le h4
    unfold cut
    convert D.y6.mix D.y7 zero_lt_one ht hu' using 1 <;> ring
  rw [D.mult_after h4.le]
  obtain ⟨t,ht,hu',rfl⟩ := weights h4.le hi
  have eq : (2*((1-t)*cut l+t*(1/2))-2.5*l)/den l =
      (1-t)*1+t*((1-2.5*l)/den l) := by
    have pos := D.pt.ne'
    field_simp
    unfold cut den
    ring
  rw [eq]
  unfold cut den
  convert D.y7.mix D.y8 zero_lt_one ht hu' using 1 <;> ring

theorem Model.sideY (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ q * priceY e u T * mult l u := by
  have G := D.baseY hu hi
  have hn := D.nn
  have he := D.hi
  have z := h_mono G.M1
    (show max (u+e/2) (1-u-e-T) ≤ 1 from max_le (by linarith) (by linarith))
    (max_le_max le_rfl (by linarith))
  refine G.bound.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (h u)) z)
    (mul_pos (mul_pos G.p0 G.w0) G.b0).le).trans_eq ?_)
  simp only [priceY,factor,baseW,firstW,first,scale,prob,zero_div,sub_zero,div_one]
  ring

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Model.sideY
