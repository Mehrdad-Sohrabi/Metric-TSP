import Reservations.ProposalAverage
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The second average in the witness case I
Both margins, e/4 and 3e/4, are treated by one inequality.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
set_option maxHeartbeats 2700000
variable {e a j u l m M d b : ℝ} {v w : Pole} (D : Input e a j u l v w)

include D in
theorem second_side (hB : 0 ≤ b) (hB' : b ≤ 0.75) (hd : d = t e u v w + total v w)
    (hs : d + v.z e + b*e ≤ v.saving) :
    retention * (h v.p.mass * ((d+b*e)*w.p.link)) ≤ v.term w := by
  have hz : v.z e ≤ 1 := by linarith only [D.z_half]
  have hb := mul_le_mul_of_nonneg_right hB' D.e0
  have h₁ : d + v.z e + b*e ≤ 1 := by
    linarith only [D.d_upper,D.z_bound,D.share,D.e0,hb,hd]
  have h₂ : d+b*e ≤ (1-v.z e)*v.saving := by
    linarith only [mul_nonneg D.left.z_nn (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hz)]
  have h₃ : 0 ≤ v.saving := by
    linarith only [hs,D.eligible,hd,total_nn v w,D.left.z_nn,mul_nonneg hB D.e0]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ D.right.link0) (h_nn D.left.mass0))
    retention_pos.le).trans (v.scaled w hz D.inside D.left.mass0 D.right.link0 h₃)

def secondW (e u b lam : ℝ) := u+(lam+b-1/2)*e

include D in
theorem CaseI.second (B : CaseI e a u l v w) (hB : 0 ≤ b) (hB' : b ≤ 0.75)
    (hv : t e u v w + total v w + v.z e + b*e ≤ v.saving)
    (hw : t e u v w + total v w + w.z e + b*e ≤ w.saving) :
    retention * (t e u v w + total v w) * (h v.p.mass + h w.p.mass) *
      secondW e u b (weight (u-total v w-e/2)) ≤ v.term w + w.term v := by
  let d := t e u v w + total v w
  let m := u-total v w-e/2
  let lam := weight m
  have h₁ := second_side D hB hB' rfl hv
  have h₂ := second_side D.swap hB hB' (show d = t e u w v + total w v by
    rw [t_swap,total_swap]) hw
  have hwgt := (B.window D).weighted
    (sub_nonneg.mpr (B.swap.delta D.swap)) (sub_nonneg.mpr (B.delta D))
    (show e ≤ w.p.link - (u-e/2) + (v.p.link - (u-e/2)) by linarith only [B.sum_delta D])
  have hδ : (h v.p.mass + h w.p.mass)*(u-e/2 + lam*e) ≤
      h v.p.mass*w.p.link + h w.p.mass*v.p.link := by
    dsimp only [lam,m]
    linarith only [hwgt]
  have hd : 0 ≤ d := add_nonneg D.eligible.le (total_nn v w)
  have h₃ : d * secondW e u b lam ≤ (d+b*e)*(u-e/2 + lam*e) := by
    have h₄ : 0 ≤ u-e/2 + lam*e - d :=
      by linarith only [show d ≤ u-e from D.d_upper,D.e0,mul_nonneg (weight_range m).1 D.e0]
    unfold secondW
    linarith only [mul_nonneg (mul_nonneg hB D.e0) h₄]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg retention_pos.le
    (add_nonneg (h_nn D.left.mass0) (h_nn D.right.mass0)))
  have h₅ := mul_le_mul_of_nonneg_left hδ
    (mul_nonneg retention_pos.le (add_nonneg hd (mul_nonneg hB D.e0)))
  change retention * d * (h v.p.mass + h w.p.mass) * secondW e u b lam ≤ _
  change retention * (h v.p.mass * ((d+b*e)*w.p.link)) ≤ v.term w at h₁
  linarith only [h₁,h₂,h₄,h₅]

include D in
theorem CaseI.second_plain (B : CaseI e a u l v w) :
    retention * (t e u v w + total v w) * (h v.p.mass + h w.p.mass) *
      secondW e u (1/4) (weight (u-total v w-e/2)) ≤ v.term w + w.term v := by
  have hw := B.swap.margin D.swap
  rw [t_swap,total_swap] at hw
  exact B.second D (by norm_num) (by norm_num) (by linarith only [B.margin D]) (by linarith only [hw])

include D in
theorem CaseI.second_full (B : CaseI e a u l v w) (hL : l = 0) :
    retention * (t e u v w + total v w) * (h v.p.mass + h w.p.mass) *
      secondW e u 0.75 (weight (u-total v w-e/2)) ≤ v.term w + w.term v := by
  have hw := B.swap.margin_full D.swap hL
  rw [t_swap,total_swap] at hw
  exact B.second D (by norm_num) le_rfl (B.margin_full D hL) hw

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.CaseI.second_full
