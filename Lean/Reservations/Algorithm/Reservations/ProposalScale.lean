import Reservations.ProposalSecond
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Removing the witness excess from the two small-excess averages -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
set_option maxHeartbeats 2600000
variable {e a j u l m M A d : ℝ} {v w : Pole} (D : Input e a j u l v w)

def prob (e a : ℝ) := 1-(e+a)/2

def margin1 (e a u A m : ℝ) := prob e a * firstW e a u (1.5*a) A (weight m)
def margin2 (e u m : ℝ) := prob e e * secondW e u (1/4) (weight m)

def assigned1 (e u A m : ℝ) := prob e 0 * firstW e 0 u 0 A (weight m)
def assigned2 (e u m ξ : ℝ) := prob e 0 * secondW e u (1/2-ξ) (weight m)

theorem pb_nn (he : e ≤ 0.24) (ha : a ≤ e) : 0 ≤ prob e a := by
  unfold prob; linarith

theorem pb_anti {t : ℝ} (h : a ≤ t) : prob e t ≤ prob e a := by
  unfold prob; linarith

theorem plain_first {c : ℝ} (hc : a ≤ c) (hl : l ≤ 1.5*a) (he : e ≤ 0.24)
    (ha : a ≤ e) (u A m : ℝ) (h : 0 ≤ firstW e c u (1.5*c) A (weight m)) :
    margin1 e c u A m ≤ prob e a * firstW e a u l A (weight m) := by
  refine (mul_le_mul_of_nonneg_right (pb_anti hc) h).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pb_nn he ha)
  unfold firstW baseW
  have hw := (weight_range m).2
  linarith only [hc,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hc),
    mul_nonneg (show 0 ≤ 1-weight m by linarith only [hw]) (sub_nonneg.mpr hl)]

theorem assigned_first {A : ℝ} (he : e ≤ 0.24) (ha : a ≤ e) (ha0 : 0 ≤ a) (hu : 0 ≤ u)
    (hA : 0 ≤ A) (m : ℝ) :
    assigned1 e u A m ≤ prob e a * firstW e a u 0 A (weight m) := by
  have p : 0 ≤ u + A + (e-a)/2 + weight m*(1-e-a/2) :=
    add_nonneg (by linarith only [hu,hA,ha]) (mul_nonneg (weight_range m).1
      (by linarith only [he,ha]))
  unfold assigned1 prob firstW baseW
  linarith only [mul_nonneg ha0 p]

theorem assigned_second {ξ : ℝ} (he0 : 0 ≤ e) (he : e ≤ 0.24) (ha : a ≤ e)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2) (m : ℝ)
    (hk : (e ≤ 0.20 ∧ ξ = 0.10) ∨ ξ = 0.12) :
    assigned2 e u m ξ ≤ prob e a * secondW e u 0.75 (weight m) := by
  have hz : (u + (0.25 + weight m)*e)/2 ≤ (0.25+ξ)*(1-e/2) := by
    have ht := mul_le_mul_of_nonneg_right (weight_range m).2 he0
    rcases hk with ⟨h,rfl⟩|rfl
    · linarith only [ht,h,hu']
    linarith only [ht,he,hu']
  have hn : 0 ≤ secondW e u 0.75 (weight m) := by
    unfold secondW
    exact add_nonneg hu (mul_nonneg (by linarith only [(weight_range m).1]) he0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pb_anti ha) hn)
  unfold assigned2 prob secondW
  linarith only [mul_le_mul_of_nonneg_left hz he0]

def fullTerm (e a : ℝ) (v w : Pole) := prob e a * (v.term w + w.term v)
def coefficient (d : ℝ) (v w : Pole) := retention * d * (h v.p.mass + h w.p.mass)

include D in
theorem Input.u0 : 0 ≤ u := D.e0.trans D.e_lt.le

include D in
theorem Input.value_nn : 0 ≤ fullTerm e a v w := by
  have nn {v w : Pole} (D : Input e a j u l v w) : 0 ≤ v.term w :=
    mul_nonneg (mul_nonneg (mul_nonneg
      ((mul_nonneg retention_pos.le (show 0 ≤ 1-v.z e by linarith only [D.z_half])).trans D.inside)
      D.right.link0) (h_nn D.left.mass0)) (le_max_left _ _)
  exact mul_nonneg (pb_nn D.cap D.a_le) (add_nonneg (nn D) (nn D.swap))

include D in
theorem Input.coeff_nn (hd : 0 ≤ d) : 0 ≤ coefficient d v w :=
  mul_nonneg (mul_nonneg retention_pos.le hd) (add_nonneg (h_nn D.left.mass0) (h_nn D.right.mass0))

include D in
theorem scale_first {c : ℝ} (hd : 0 ≤ d) (hc : a ≤ c) (hc' : c ≤ e)
    (h : coefficient d v w * firstW e a u l A (weight m) ≤ v.term w + w.term v) :
    coefficient d v w * margin1 e c u A m ≤ fullTerm e a v w := by
  have hnn := D.coeff_nn hd
  rcases le_total 0 (firstW e c u (1.5*c) A (weight m)) with hz|hz
  · refine (mul_le_mul_of_nonneg_left (plain_first hc D.Lcap D.cap D.a_le u A m hz) hnn).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (pb_nn D.cap D.a_le)
  exact (mul_nonpos_of_nonneg_of_nonpos hnn
    (mul_nonpos_of_nonneg_of_nonpos (pb_nn D.cap hc') hz)).trans D.value_nn

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.scale_first
