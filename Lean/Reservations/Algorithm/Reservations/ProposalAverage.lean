import Reservations.ProposalCases
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The first weighted lower bound for a proposal pair -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
set_option maxHeartbeats 2900000
set_option maxRecDepth 5100

variable {e a j u l m M d A : ℝ} {v w : Pole} (D : Input e a j u l v w)

theorem Pole.scaled (v w : Pole) {z : ℝ} (_hz : z ≤ 1) (hπ : retention * (1-z) ≤ v.p.inside)
    (hm : 0 ≤ v.p.mass) (hl : 0 ≤ w.p.link) (hs : 0 ≤ v.saving) :
    retention * (h v.p.mass * ((1-z)*v.saving*w.p.link)) ≤ v.term w := by
  have ht := mul_le_mul_of_nonneg_left hπ
    (mul_nonneg (mul_nonneg (h_nn hm) hs) hl)
  rw [Pole.term,Rate.term,Rate.single,max_eq_right hs]
  unfold h at ht ⊢
  linarith only [ht]

theorem weighted_floor {z h₁ δ d x : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1)
    (hd : 0 ≤ d) (hh : d ≤ h₁) (hδ : d ≤ δ) (hx : x + z ≤ h₁ + δ - d)
    (hm : x + z ≤ 1) : d*x ≤ (1-z)*h₁*δ := by
  have mul : d*(x+z) ≤ h₁*δ := by
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hδ),
      mul_le_mul_of_nonneg_left hx hd]
  have cap := mul_nonneg (mul_nonneg hd hz) (sub_nonneg.mpr hm)
  linarith only [cap,mul_le_mul_of_nonneg_left mul (sub_nonneg.mpr hu)]

include D in
theorem first_side (hA : 0 ≤ A) (eq : d = t e u v w + A)
    (hs : d ≤ v.saving) (hl : d ≤ w.p.link) :
    retention * (h v.p.mass * (d*(baseW e a u l A + pad e a l v w))) ≤ v.term w := by
  have hz : v.z e ≤ 1 := by linarith only [D.z_half]
  have hd : 0 ≤ d := by linarith only [D.eligible,eq,hA]
  have h := weighted_floor D.left.z_nn hz hd hs hl
    (show baseW e a u l A + pad e a l v w + v.z e ≤ v.saving + w.p.link - d
      by linarith only [D.budget A,eq]) (by linarith only [D.limit hA])
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (h_nn D.left.mass0))
    retention_pos.le).trans (v.scaled w hz D.inside D.left.mass0 D.right.link0 (hd.trans hs))

def firstW (e a u l A lam : ℝ) := baseW e a u l A + lam*(l+(e+a)/2)

include D in
theorem first_average (W : Window e m M v.p.mass w.p.mass) (hA : 0 ≤ A)
    (eq : d = t e u v w + A) (hv : d ≤ v.saving) (hw : d ≤ w.saving)
    (hv' : d ≤ v.p.link) (hw' : d ≤ w.p.link) :
    retention * d * (h v.p.mass + h w.p.mass) * firstW e a u l A (weight m) ≤
      v.term w + w.term v := by
  have hh := W.weighted D.pad_nn D.swap.pad_nn D.pad_sum
  have h₁ := first_side D hA eq hv hw'
  have h₂ := first_side D.swap hA (by rw [t_swap]; exact eq : d = t e u w v + A) hw hv'
  have hd : 0 ≤ d := by linarith only [D.eligible,eq,hA]
  unfold firstW
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh (mul_nonneg retention_pos.le hd)]

include D in
theorem Input.d_upper : t e u v w + total v w ≤ u-e := by
  unfold t target
  linarith only [D.left.j_nn,D.right.j_nn]

include D in
theorem CaseI.first (B : CaseI e a u l v w) :
    retention * (t e u v w + total v w) * (h v.p.mass + h w.p.mass) *
      firstW e a u l (total v w) (weight (u-total v w-e/2)) ≤ v.term w + w.term v := by
  have hw := B.swap.margin D.swap
  rw [t_swap,total_swap] at hw
  exact first_average D (B.window D) (total_nn v w) rfl
    (by linarith only [B.margin D,D.e0,D.left.z_nn])
    (by linarith only [hw,D.e0,D.right.z_nn])
    (by linarith only [D.d_upper,D.e0,B.delta D])
    (by linarith only [D.d_upper,D.e0,B.swap.delta D.swap])

include D in
theorem CaseY.first (B : CaseY e a j u v w) :
    retention * t e u v w * (h v.p.mass + h w.p.mass) *
      firstW e a u l 0 (weight u) ≤ v.term w + w.term v := by
  exact first_average D (B.window D) le_rfl (add_zero _).symm
    (B.margin D) (by rw [← t_swap]; exact B.swap.margin D.swap)
    (B.delta D) (by rw [← t_swap]; exact B.swap.delta D.swap)

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.CaseI.first
#print axioms Reservations.Exterior.Proposals.Small.CaseY.first
