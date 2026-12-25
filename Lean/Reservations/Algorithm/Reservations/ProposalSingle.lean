import Reservations.ProposalRates
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The Poisson singleton factors used by the small-excess calculation -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Real
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200

def h (z : ℝ) := z * exp (-z)
def dh (z : ℝ) := (1-z) * exp (-z)
theorem h_deriv (z : ℝ) : HasDerivAt h (dh z) z := by
  have d := (hasDerivAt_id' z).mul (hasDerivAt_id' z).neg.exp
  convert d using 1
  · rfl
  simp only [dh,Pi.neg_apply]
  ring

theorem h_mono : MonotoneOn h (Set.Iic (1:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _)
  · exact fun t _ => (h_deriv t).continuousAt.continuousWithinAt
  · exact fun t _ => (h_deriv t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(h_deriv t).deriv]
  exact mul_nonneg (sub_nonneg.mpr (interior_subset ht)) (exp_pos _).le

theorem h_anti : AntitoneOn h (Set.Ici (1:ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun t _ => (h_deriv t).continuousAt.continuousWithinAt
  · exact fun t _ => (h_deriv t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(h_deriv t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset ht)) (exp_pos _).le

theorem h_max (z : ℝ) : h z ≤ h 1 := by
  rcases le_total z 1 with hz|hz
  · exact h_mono hz (show (1:ℝ) ≤ 1 from le_rfl) hz
  exact h_anti (show (1:ℝ) ≤ 1 from le_rfl) hz hz

theorem h_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ h z := mul_nonneg hz (exp_pos _).le

theorem reflection (e : ℝ) (he : 0 ≤ e) : h (1-e) ≤ h (1+e) := by
  let f := fun t : ℝ => h (1+t) - h (1-t)
  have deriv (t : ℝ) : HasDerivAt f (dh (1+t)+dh (1-t)) t := by
    have a := (hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' t)
    have b := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
    have c := (h_deriv (1+t)).comp t a
    have d := (h_deriv (1-t)).comp t b
    convert c.sub d using 1
    · rfl
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (deriv t).differentiableAt.differentiableWithinAt
    intro t ht
    have t0 : 0 ≤ t := interior_subset ht
    rw [(deriv t).deriv,dh,dh]
    have h₀ := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show -(1+t) ≤ -(1-t) by linarith)) t0
    linarith only [h₀]
  have hh := mono (show (0:ℝ) ≤ 0 from le_rfl) he he
  simp only [f,add_zero,sub_zero,sub_self] at hh
  exact sub_nonneg.mp hh

theorem clamp {e m z : ℝ} (he : 0 ≤ e) (hm : m ≤ 1-e)
    (hz : m ≤ z) (hu : z ≤ 1+e) : h m ≤ h z := by
  rcases le_total z 1 with h'|h'
  · exact h_mono (hz.trans h') h' hz
  have he' : 1-e ≤ 1 := by linarith
  exact (h_mono (hm.trans he') he' hm).trans ((reflection e he).trans
    (h_anti h' (h'.trans hu) hu))

theorem shift {m M t : ℝ} (hv : M ≤ 1) (ht : 0 ≤ t) (hm : m+t ≤ M-t) :
    h m + h M ≤ h (m+t) + h (M-t) := by
  let f := fun s : ℝ => h (m+s) + h (M-s)
  have deriv (s : ℝ) : HasDerivAt f (dh (m+s)-dh (M-s)) s := by
    have a := (hasDerivAt_const s m).add (hasDerivAt_id' s)
    have b := (hasDerivAt_const s M).sub (hasDerivAt_id' s)
    have c := (h_deriv (m+s)).comp s a
    have d := (h_deriv (M-s)).comp s b
    convert c.add d using 1
    · rfl
    ring
  have mono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun s _ => (deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (deriv s).differentiableAt.differentiableWithinAt
    intro s hs
    obtain ⟨hs₀,hs₁⟩ := (show s ∈ Set.Icc 0 t from interior_subset hs)
    rw [(deriv s).deriv,sub_nonneg,dh,dh]
    have h : m+s ≤ M-s := by linarith
    exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by linarith)
  have hh := mono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simpa only [f,add_zero,sub_zero] using hh

theorem paired_order {e m M x y : ℝ} (he : 0 ≤ e) (hm : m ≤ M) (hM : M ≤ 1-e)
    (hx : m ≤ x) (hy : y ≤ 1+e) (hxy : x ≤ y) (hs : m+M ≤ x+y) :
    h m + h M ≤ h x + h y := by
  rcases le_total M y with h₁|h₁
  · exact add_le_add (clamp he (hm.trans hM) hx (hxy.trans hy)) (clamp he hM h₁ hy)
  have hh := shift (m:=m) (M:=M) (t:=M-y) (by linarith) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add (h_mono (show m+(M-y) ≤ 1 by linarith) (show x ≤ 1 by linarith)
    (by linarith)) le_rfl)

theorem paired {e m M x y : ℝ} (he : 0 ≤ e) (hm : m ≤ M) (hM : M ≤ 1-e)
    (hx : m ≤ x) (hy : m ≤ y) (hx' : x ≤ 1+e) (hy' : y ≤ 1+e) (hs : m+M ≤ x+y) :
    h m + h M ≤ h x + h y := by
  rcases le_total x y with hxy|hxy
  · exact paired_order he hm hM hx hy' hxy hs
  rw [add_comm (h x)]
  exact paired_order he hm hM hy hx' hxy (by linarith only [hs])

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.paired
