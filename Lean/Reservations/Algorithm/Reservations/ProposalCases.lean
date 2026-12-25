import Reservations.ProposalPoleRate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The two witness cases and their intervals of exterior means -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
set_option maxHeartbeats 2000000

structure CaseI (e a u l : ℝ) (v w : Pole) : Prop where
  qv : u+(e+a)/4 ≤ v.q
  qw : u+(e+a)/4 ≤ w.q
  Hv : u+(e+a)/4-l/2 ≤ v.H
  Hw : u+(e+a)/4-l/2 ≤ w.H

structure CaseY (e a j u : ℝ) (v w : Pole) : Prop where
  yv : u+(e+a+j)/4 ≤ v.y
  yw : u+(e+a+j)/4 ≤ w.y

variable {e a j u l : ℝ} {v w : Pole}

theorem CaseI.swap (h : CaseI e a u l v w) : CaseI e a u l w v :=
  ⟨h.qw,h.qv,h.Hw,h.Hv⟩
theorem CaseY.swap (h : CaseY e a j u v w) : CaseY e a j u w v := ⟨h.yw,h.yv⟩

variable (A : Input e a j u l v w)

include A in
theorem CaseI.mass_min (B : CaseI e a u l v w) :
    u-total v w-e/2 ≤ v.p.mass := by
  have ho := A.left.outside
  have hw := v.top_lower
  unfold Pole.y at ho
  unfold Pole.w at hw
  unfold total
  linarith only [hw,w.top_nn,ho,A.bigI,B.qw,A.a_le]

include A in
theorem CaseI.margin (B : CaseI e a u l v w) :
    t e u v w + total v w + v.z e + e/4 ≤ v.saving := by
  unfold t target Pole.z Pole.saving
  linarith only [B.Hv,A.right.j_nn,A.Lcap,A.a_le]

include A in
theorem CaseI.margin_full (B : CaseI e a u l v w) (hl : l = 0) :
    t e u v w + total v w + v.z e + 0.75*e ≤ v.saving := by
  unfold t target Pole.z Pole.saving
  linarith only [B.Hv,A.right.j_nn,hl,A.a0]

include A in
theorem CaseI.delta (B : CaseI e a u l v w) : u-e/2 ≤ v.p.link := by
  have h := A.links
  have h' := A.right.σ0
  unfold Pole.σ at h h'
  linarith only [h,h',B.qv,A.a_le]

include A in
theorem CaseI.sum_delta (B : CaseI e a u l v w) : 2*u ≤ v.p.link+w.p.link := by
  have h := A.links
  unfold Pole.σ at h
  linarith only [h,B.qv,B.qw]

include A in
theorem CaseI.window (B : CaseI e a u l v w) :
    Window e (u-total v w-e/2) (1-u-e/2) v.p.mass w.p.mass := by
  have hr := B.swap.mass_min A.swap
  rw [total_swap] at hr
  exact ⟨A.e0,by linarith only [A.share,total_nn v w],
    by linarith only [A.e_lt,A.e0],A.left.mass0,A.right.mass0,B.mass_min A,hr,
    A.left.massBound,A.right.massBound,by linarith only [A.mass_sum]⟩

include A in
theorem CaseY.q_min (B : CaseY e a j u v w) : u-e/2+a+v.w ≤ v.q := by
  have y := A.bigY
  have h := B.yw
  unfold Pole.y at y h
  unfold Pole.w
  linarith only [y,h,A.witness]

include A in
theorem CaseY.margin (B : CaseY e a j u v w) : t e u v w ≤ v.saving := by
  have h := A.leaks
  have hw := A.right.L0
  unfold Pole.lost at h hw
  unfold t Pole.saving
  linarith only [h,hw,B.q_min A,A.Lcap,A.a_le,A.target_nn]

include A in
theorem CaseY.delta (B : CaseY e a j u v w) : t e u v w ≤ v.p.link := by
  have h := A.links
  have hw := A.right.σ0
  unfold Pole.σ at h hw
  unfold t target total
  linarith only [h,hw,B.q_min A,A.a0,A.left.j_nn,A.right.j_nn,v.top_lower,w.top_nn]

include A in
theorem CaseY.a_max (B : CaseY e a j u v w) : a ≤ 1-2*u := by
  linarith only [A.bigY,B.yv,B.yw]

include A in
theorem CaseY.window (B : CaseY e a j u v w) :
    Window e u (max (u+e/2) (1-u-e-total v w)) v.p.mass w.p.mass := by
  refine ⟨A.e0,le_max_of_le_left (by linarith only [A.e0]),
    max_le (by linarith only [A.share,A.cap]) (by linarith only [A.e_lt,A.e0,total_nn v w]),
    A.left.mass0,A.right.mass0,
    by linarith only [A.left.outside,B.yv,A.witness,A.a0],
    by linarith only [A.right.outside,B.yw,A.witness,A.a0],
    A.left.massBound,A.right.massBound,?_⟩
  rw [add_max]
  exact max_le (by linarith only [B.yv,B.yw,A.exits,A.a0]) (by linarith only [A.mass_sum])

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.CaseY.window
#print axioms Reservations.Exterior.Proposals.Small.CaseI.window
