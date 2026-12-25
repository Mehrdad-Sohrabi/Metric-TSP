import Reservations.ProposalSmallModel
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The pole estimate and the shared link slack of §8 -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open HeadPole
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200

variable {e a j u l : ℝ} {v w : Pole}

theorem short_pole {r b e : ℝ} (hr : 0 ≤ r) (he : e ≤ 0.24)
    (hz : extra e r b + e/2 - (b-1) ≤ 1/2) :
    r - extra e r b ≤ 0.0091 * (1 - (extra e r b + e/2 - (b-1))) := by
  by_cases h : r/2 ≤ extra e r b
  · have h₁ : r - extra e r b ≤ 0.0091/2 := by
      by_cases hk : 0.0091 < r
      · rw [extra,ite_eq_left hk]
        linarith
      linarith only [h,hk]
    linarith only [hz,h₁]
  have hr' : r ≤ 0.0091 := by
    by_contra! hn
    rw [extra,ite_eq_left hn] at h
    linarith
  have hb : 0.91 ≤ b := by
    by_contra! hn
    rw [extra,ite_eq_right hr'.not_gt,ite_eq_left hn] at h
    exact h le_rfl
  rw [extra,ite_eq_right hr'.not_gt,ite_eq_right hb.not_gt]
  have h₀ : 0 ≤ unused b := le_max_left _ _
  have h₁ : unused b ≤ 0.09 := max_le (by norm_num) (by linarith)
  have h₂ : 1-b ≤ unused b := le_max_right _ _
  rcases le_total (b-1-e/2) ((0.122 + unused b)*r) with hm|hm
  · rw [max_eq_left hm]
    have h₃ : (0.122+unused b)*r ≤ 0.212*0.0091 :=
      mul_le_mul (by linarith) hr' hr (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 1-(0.122+unused b) by linarith)
    linarith only [h₂,h₃,h₄,he]
  rw [max_eq_right hm]
  have h₅ := mul_nonneg (show 0 ≤ 0.122 + unused b by linarith) hr
  linarith only [hm,h₅,hr']

def retention : ℝ := 1 - 0.0091

theorem retention_pos : 0 < retention := by norm_num [retention]

theorem Input.inside (A : Input e a j u l v w) :
    retention * (1-v.z e) ≤ v.p.inside := by
  have h := short_pole A.left.r0 A.cap (b:=v.b) A.z_half
  unfold retention Pole.z Pole.j Pole.w
  linarith only [h,A.left.inside]

def pad (e a l : ℝ) (v w : Pole) := l - v.lost + (e+a)/2 - w.σ

theorem Input.pad_nn (A : Input e a j u l v w) : 0 ≤ pad e a l v w := by
  unfold pad
  linarith only [A.leaks,A.links,A.right.L0,A.left.σ0]

theorem Input.pad_sum (A : Input e a j u l v w) :
    l+(e+a)/2 ≤ pad e a l v w + pad e a l w v := by
  unfold pad
  linarith only [A.leaks,A.links]

def baseW (e a u l A : ℝ) := 1-u-e+a/2-A-l

theorem Input.budget (D : Input e a j u l v w) (A : ℝ) :
    baseW e a u l A + v.z e + pad e a l v w ≤
      v.saving + w.p.link - (t e u v w + A) := by
  have hv := v.top_lower
  have hw := w.top_lower
  have y := D.bigY
  unfold Pole.y at y
  unfold baseW Pole.z pad Pole.lost Pole.σ Pole.saving t target total
  unfold Pole.w at hv hw ⊢
  linarith only [D.witness,D.right.j_nn,hv,hw,y]

theorem Input.limit (D : Input e a j u l v w) {A : ℝ} (hA : 0 ≤ A) :
    baseW e a u l A + v.z e + pad e a l v w ≤ 1 := by
  unfold baseW pad
  linarith only [D.left.L0,D.right.σ0,D.z_bound,D.a_le,hA]

theorem Input.mass_sum (D : Input e a j u l v w) :
    1-total v w-e ≤ v.p.mass + w.p.mass := by
  have ex := D.exits
  have hv := v.top_lower
  have hw := w.top_lower
  unfold Pole.y at ex
  unfold Pole.w at hv hw
  unfold total
  linarith only [D.bigI,ex,hv,hw,D.a_le]

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.Input.inside
#print axioms Reservations.Exterior.Proposals.Small.Input.budget
