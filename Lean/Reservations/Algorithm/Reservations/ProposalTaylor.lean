import Reservations.ProposalSingle
import Mathlib.Analysis.Convex.Deriv
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Rational lower bound used by the §8 head-price vertex tests
The sign follows on the whole nonnegative half-line by differentiating
the product of the degree-seven polynomial with the exponential.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Real
set_option maxHeartbeats 2500000
set_option maxRecDepth 6600

def exp7 (z : ℝ) := 1-z+z^2/2-z^3/6+z^4/24-z^5/120+z^6/720-z^7/5040

theorem exp7_deriv (z : ℝ) :
    HasDerivAt exp7 (-exp7 z-z^7/5040) z := by
  have d := hasDerivAt_id' z
  have a := ((hasDerivAt_const z (1:ℝ)).sub d).add ((d.pow 2).div_const 2)
  have b := (a.sub ((d.pow 3).div_const 6)).add ((d.pow 4).div_const 24)
  have c := (b.sub ((d.pow 5).div_const 120)).add ((d.pow 6).div_const 720)
  convert c.sub ((d.pow 7).div_const 5040) using 1
  · rfl
  unfold exp7
  norm_num
  ring

theorem exp7_lower {x : ℝ} (hx : 0 ≤ x) : exp7 x ≤ exp (-x) := by
  let g := fun z : ℝ => exp7 z * exp z
  have deriv (z : ℝ) : HasDerivAt g (-(z^7/5040*exp z)) z := by
    convert (exp7_deriv z).mul (hasDerivAt_exp z) using 1
    ring
  have anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun z _ => (deriv z).continuousAt.continuousWithinAt
    · exact fun z _ => (deriv z).differentiableAt.differentiableWithinAt
    intro z hz
    rw [(deriv z).deriv]
    exact neg_nonpos.mpr (mul_nonneg (div_nonneg (pow_nonneg (interior_subset hz) 7)
      (by norm_num)) (exp_pos _).le)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  exact (anti (show (0:ℝ) ≤ 0 by norm_num) hx hx).trans_eq (by norm_num [g,exp7])

def h7 (x : ℝ) := x * exp7 x

theorem h7_lower {x : ℝ} (hx : 0 ≤ x) : h7 x ≤ h x :=
  mul_le_mul_of_nonneg_left (exp7_lower hx) hx

theorem h_concave : ConcaveOn ℝ (Set.Iic 1) h := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Iic _)
  · exact fun z _ => (h_deriv z).continuousAt.continuousWithinAt
  · exact fun z _ => (h_deriv z).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  rw [(h_deriv x).deriv,(h_deriv y).deriv,dh,dh]
  exact mul_le_mul (sub_le_sub_left hxy _) (exp_le_exp.mpr (neg_le_neg hxy))
    (exp_pos _).le (sub_nonneg.mpr (interior_subset hx))

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.h7_lower
#print axioms Reservations.Exterior.Proposals.Small.h_concave
