import Reservations.ProposalTodayBounds

/-!
# The Y side for all widths and all reserves

The mass cap switches at (1-e)/2, while the second singleton lower
bound switches at 1/3-e/6. The two weight discontinuities and these
two points split the whole interval into five affine pieces.
-/
noncomputable section

namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
variable {e q u T d : ℝ}

theorem Bounds.lowerY (A : Bounds e q d) (hn : 0 ≤ e) (_he : e ≤ 0.24)
    (hu : e < u) (hi : u ≤ 1/2) :
    let a := min e (1-2*u)
    Good 1 (q*retention*prob e a) (firstW e a u (1.5*a) 0 (weight u)) 1 u
      (max (u+e/2) (1-2*u)) := by
  dsimp only [prob,firstW,baseW,retention]
  rcases lt_or_ge u 0.15 with h1|h1
  · rw [weight,ite_eq_left h1,min_eq_left (by linarith),max_eq_right (by linarith)]
    obtain ⟨t,ht,hu',rfl⟩ := weights hu.le h1.le
    convert A.y1.mix A.y2 zero_lt_one ht hu' using 1 <;> ring
  rcases lt_or_ge u 0.25 with h2|h2
  · rw [weight,ite_eq_right h1.not_gt,ite_eq_left h2,min_eq_left (by linarith),
      max_eq_right (by linarith)]
    obtain ⟨t,ht,hu',rfl⟩ := weights h1 h2.le
    convert A.y3.mix A.y4 zero_lt_one ht hu' using 1 <;> ring
  rw [weight,ite_eq_right h1.not_gt,ite_eq_right h2.not_gt]
  rcases le_or_gt u (1/3-e/6) with h3|h3
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    obtain ⟨t,ht,hu',rfl⟩ := weights h2 h3
    convert A.y5.mix A.y6 zero_lt_one ht hu' using 1 <;> ring
  rw [max_eq_left (by linarith)]
  rcases le_or_gt u (0.5-e/2) with h4|h4
  · rw [min_eq_left (by linarith)]
    obtain ⟨t,ht,hu',rfl⟩ := weights h3.le h4
    convert A.y6.mix A.y7 zero_lt_one ht hu' using 1 <;> ring
  rw [min_eq_right (by linarith)]
  obtain ⟨t,ht,hu',rfl⟩ := weights h4.le hi
  convert A.y7.mix A.y8 zero_lt_one ht hu' using 1 <;> ring

theorem Bounds.sideY (A : Bounds e q d) (hn : 0 ≤ e) (he : e ≤ 0.24)
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ q * factorY e u T := by
  have g := A.lowerY hn he hu hi
  dsimp only at g
  have z := h_mono g.M1
    (show max (u+e/2) (1-u-e-T) ≤ 1 from max_le (by linarith) (by linarith))
    (max_le_max le_rfl (by linarith))
  refine g.bound.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (h u)) z)
    (mul_pos (mul_pos g.p0 g.w0) g.b0).le).trans_eq ?_)
  simp only [factorY,factor,margin1,zero_div,sub_zero,div_one]
  ring

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Bounds.sideY
