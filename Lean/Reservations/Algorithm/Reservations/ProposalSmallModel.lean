import Reservations.ProposalWeights
import Reservations.SiteProposalDebt
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The small-excess two-pole calculation
Each pole carries its cut excess, exterior mass, full and available
witness mass, and the rates of the conditional sampling process.
The same calculation allows a leakage bound of zero for the assigned
alternative using the full witness masses.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Finset TSPGap HeadPole
set_option maxHeartbeats 2300000
set_option maxRecDepth 5400

structure Pole where
  r : ℝ
  b : ℝ
  q : ℝ
  H : ℝ
  p : Rate

def Pole.w (v : Pole) := v.b - 1
def Pole.j (v : Pole) (e : ℝ) := extra e v.r v.b
def Pole.z (v : Pole) (e : ℝ) := v.j e + e/2 - v.w
def Pole.top (v : Pole) := unused v.b
def Pole.σ (v : Pole) := v.q - v.p.link
def Pole.lost (v : Pole) := v.q - v.H
def Pole.y (v : Pole) := v.b - v.q
def Pole.saving (v : Pole) := v.H - v.w
def Pole.term (v w : Pole) := v.p.term w.p (max 0 v.saving)
def total (v w : Pole) := v.top + w.top
def target (e : ℝ) (v w : Pole) := total v w + (v.j e + w.j e)
def t (e u : ℝ) (v w : Pole) := u - target e v w - e

structure PoleOK (e j : ℝ) (v : Pole) : Prop where
  r0 : 0 ≤ v.r
  bmax : v.b ≤ 1 + (e + v.r)/2
  L0 : 0 ≤ v.lost
  σ0 : 0 ≤ v.σ
  link0 : 0 ≤ v.p.link
  mass0 : 0 ≤ v.p.mass
  massBound : v.p.mass ≤ 1+e
  inside : v.b - v.r - e/2 ≤ v.p.inside
  outside : v.y - j/2 ≤ v.p.mass

structure Input (e a j u l : ℝ) (v w : Pole) : Prop where
  e0 : 0 ≤ e
  cap : e ≤ 0.24
  a0 : 0 ≤ a
  j0 : 0 ≤ j
  witness : a+j ≤ e
  share : u ≤ 1/2
  eligible : 0 < t e u v w
  left : PoleOK e j v
  right : PoleOK e j w
  Lcap : l ≤ 1.5*a
  leaks : v.lost + w.lost ≤ l
  links : v.σ + w.σ ≤ (e+a)/2
  exits : v.y + w.y - j/2 ≤ v.p.mass + w.p.mass
  bigI : v.q + w.q ≤ 1 + (e+a-j)/2
  bigY : v.y + w.y ≤ 1 + (e+j-a)/2

variable {e a j u l : ℝ} {v w : Pole}

theorem total_swap (v w : Pole) : total w v = total v w := add_comm _ _
theorem target_swap (e : ℝ) (v w : Pole) : target e w v = target e v w := by
  rw [target,target,total_swap,add_comm (w.j e)]
theorem t_swap (e u : ℝ) (v w : Pole) : t e u w v = t e u v w := by
  rw [t,t,target_swap]

theorem Input.swap (A : Input e a j u l v w) : Input e a j u l w v :=
  ⟨A.e0,A.cap,A.a0,A.j0,A.witness,A.share,(t_swap e u v w).symm ▸ A.eligible,
    A.right,A.left,A.Lcap,(add_comm _ _).trans_le A.leaks,
    (add_comm _ _).trans_le A.links,by rw [add_comm w.y,add_comm w.p.mass]; exact A.exits,
    (add_comm _ _).trans_le A.bigI,(add_comm _ _).trans_le A.bigY⟩

theorem Pole.top_nn (v : Pole) : 0 ≤ v.top := le_max_left _ _
theorem Pole.top_lower (v : Pole) : -v.w ≤ v.top := by
  rw [Pole.w,neg_sub]
  exact le_max_right _ _

theorem total_nn (v w : Pole) : 0 ≤ total v w := add_nonneg v.top_nn w.top_nn

theorem PoleOK.j_nn (h : PoleOK e j v) : 0 ≤ v.j e := extra_nn h.r0 _ _

theorem PoleOK.z_nn (h : PoleOK e j v) : 0 ≤ v.z e := by
  have h₁ := h.bmax
  unfold Pole.z Pole.j Pole.w extra
  split_ifs with a b
  · linarith only [h₁,a]
  · linarith only [h₁]
  linarith only [le_max_right ((0.122 + unused v.b)*v.r) (v.b-1-e/2)]

theorem Input.target_nn (A : Input e a j u l v w) : 0 ≤ target e v w :=
  add_nonneg (total_nn _ _) (add_nonneg A.left.j_nn A.right.j_nn)

theorem Input.T_bound (A : Input e a j u l v w) : total v w < u-e := by
  have h := A.eligible
  unfold t target at h
  linarith only [h,A.left.j_nn,A.right.j_nn]

theorem Input.e_lt (A : Input e a j u l v w) : e < u := by
  linarith only [total_nn v w,A.T_bound]

theorem Input.a_le (A : Input e a j u l v w) : a ≤ e := by
  linarith only [A.j0,A.witness]

theorem Input.z_bound (A : Input e a j u l v w) : v.z e ≤ u-e/2 := by
  have h := A.eligible
  unfold t target total at h
  unfold Pole.z
  linarith only [h,A.right.j_nn,w.top_nn,v.top_lower]

theorem Input.z_half (A : Input e a j u l v w) : v.z e ≤ 1/2 := by
  linarith only [A.z_bound,A.share,A.e0]

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.Input.z_half
