import Reservations.ProposalTodayCap

/-! # Capped head prices on the Y side -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 3000000
variable {e q u T : ℝ}

theorem Cap.lowerY (A : Cap e q) (_hn : 0 ≤ e) (he : e ≤ 0.14)
    (hu : e < u) (hi : u ≤ 0.28) :
    let a := min e (1-2*u)
    Good 1 (q*retention*prob e a) (firstW e a u (1.5*a) 0 (weight u)) 1 u
      (1-2*u) := by
  dsimp only [prob,firstW,baseW,retention]
  rw [min_eq_left (by linarith)]
  rcases lt_or_ge u 0.15 with h1|h1
  · rw [weight,ite_eq_left h1]
    obtain ⟨t,ht,hu',rfl⟩ := weights hu.le h1.le
    convert A.y1.mix A.y2 zero_lt_one ht hu' using 1 <;> ring
  rcases lt_or_ge u 0.25 with h2|h2
  · rw [weight,ite_eq_right h1.not_gt,ite_eq_left h2]
    obtain ⟨t,ht,hu',rfl⟩ := weights h1 h2.le
    convert A.y3.mix A.y4 zero_lt_one ht hu' using 1 <;> ring
  rw [weight,ite_eq_right h1.not_gt,ite_eq_right h2.not_gt]
  obtain ⟨t,ht,hu',rfl⟩ := weights h2 hi
  convert A.y5.mix A.y6 zero_lt_one ht hu' using 1 <;> ring

theorem Cap.sideY (A : Cap e q) (hn : 0 ≤ e) (he : e ≤ 0.14)
    (hu : e < u) (hi : u ≤ 0.28) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ q * factorY e u T := by
  have g := A.lowerY hn he hu hi
  dsimp only at g
  have z := h_mono g.M1
    (show max (u+e/2) (1-u-e-T) ≤ 1 from max_le (by linarith) (by linarith))
    ((show 1-2*u ≤ 1-u-e-T by linarith).trans (le_max_right _ _))
  refine g.bound.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (h u)) z)
    (mul_pos (mul_pos g.p0 g.w0) g.b0).le).trans_eq ?_)
  simp only [factorY,factor,margin1,zero_div,sub_zero,div_one]
  ring

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Cap.sideY
