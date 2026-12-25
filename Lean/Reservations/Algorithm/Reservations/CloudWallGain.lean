import Reservations.CloudWallGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The case Y estimate with a share of the conditional loss used away from both poles. The singleton improvement holds up to excess 0.4 by a direct endpoint estimate. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

private theorem end_gain {x : ℝ} (h : 1.359 ≤ x) (h' : x ≤ 1.4) :
    Small.h 0.641 ≤ Small.h x := by
  have h₁ : Small.h 0.641 ≤ 0.339 := by
    rw [Small.h,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.641) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith only [H]
  have h₂ : (0.339:ℝ) ≤ Small.h 1.4 :=
    le_trans (by norm_num [h7,exp7]) (h7_lower (by norm_num))
  exact h₁.trans (h₂.trans (h_anti (show 1 ≤ x by linarith) (show (1:ℝ) ≤ 1.4 by norm_num) h'))

def raisedFloor (e t d : ℝ) := max 0 (0.5-t-e+d)

def raisedWeight (e t z d : ℝ) :=
  (1-e/2)*base t z*(box e z*(V e-z+d)+z*raisedFloor e t d) +
    (1-e)*box e z*raisedFloor e t d*0.0335

def raisedPrice (e t z d : ℝ) :=
  t + 3.41040 * raisedWeight e t z d * (0.5-t+z-e/2)

variable {e a j u l t z d : ℝ} {v w : Pole} (D : Data e a j u l t z v w)
    (B : CaseY e a j u v w) (hd : 0 ≤ d) (hcap : d ≤ e/2)
    (used : v.σ + w.σ + d ≤ (e+a)/2)

include D
include B in
theorem all_pair_gain : 2 * base t z + 0.0335 ≤ v.p.single + w.p.single := by
  have far {x : ℝ} (hx : 1.359 ≤ x) (hb : x ≤ 1+e) : base t z+0.0335 ≤ h x :=
    (add_le_add D.base_le le_rfl).trans ((h_gain D.share_max).trans
      ((h_mono (show u+0.141 ≤ 1 by linarith only [D.share_max]) (by norm_num : (0.641:ℝ) ≤ 1)
        (by linarith only [D.share_max])).trans (end_gain hx (by linarith only [hb,D.cap]))))
  rcases le_total 1.359 v.p.mass with g|g
  · have a : base t z + 0.0335 ≤ v.p.single := far g D.left.massBound
    linarith only [a,Y_single D.swap B.swap]
  rcases le_total 1.359 w.p.mass with h|h
  · have a : base t z + 0.0335 ≤ w.p.single := far h D.right.massBound
    linarith only [a,Y_single D B]
  have hq := paired (e:=0.359) (m:=u) (M:=u+0.141) (x:=v.p.mass) (y:=w.p.mass)
    (by norm_num) (by linarith) (by linarith only [D.share_max])
    (Y_mass D B) (Y_mass D.swap B.swap) (by linarith only [g]) (by linarith only [h])
    (by linarith only [D.exits,B.yv,B.yw,D.a0,D.low])
  refine le_trans ?_ hq
  linarith only [D.base_le,h_gain D.share_max]

include used in
theorem adjusted_raised : V e - z + d + a/2 ≤ v.p.link + w.p.link := by
  have Y := D.bigY
  have h₁ := v.top_lower
  have h₂ := w.top_lower
  unfold Pole.σ at used
  unfold Pole.y at Y
  unfold Pole.w at h₁ h₂
  unfold V
  linarith only [used,Y,h₁,h₂,D.total_fees,D.left.j_nn,D.right.j_nn,D.witness]

include used B in
theorem raised_link : raisedFloor e t d ≤ v.p.link := by
  refine max_le D.left.link0 ?_
  have σ := D.right.σ0
  unfold Pole.σ at used σ
  linarith only [used,σ,Y_q_min D B,D.share,D.a0,D.total_fees,
    D.left.j_nn,D.right.j_nn,v.top_lower,w.top_nn]

include B used in
theorem both_raised :
    (base t z * (box e z * (V e-z+d+a/2) + z*raisedFloor e t d) +
       box e z * raisedFloor e t d * 0.0335) *
      max 0 (u-e/2-l) ≤ v.term w + w.term v := by
  have hh' := paired_price D.base_pos D.box_pos (le_max_left 0 (0.5-t-e+d)) D.z0
    (add_nonneg v.top_nn D.left.j_nn) (add_nonneg w.top_nn D.right.j_nn) D.total_fees
    (raised_link D B used) (raised_link D.swap B.swap (by rw [add_comm w.σ]; exact used))
    (adjusted_raised D used) (Y_single D B) (Y_single D.swap B.swap) (all_pair_gain D B)
  refine le_trans (mul_le_mul_of_nonneg_right hh' (le_max_left _ _)) ?_
  rw [add_mul]
  exact add_le_add (Y_term D B) (Y_term D.swap B.swap)

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.all_pair_gain
#print axioms Reservations.Exterior.Proposals.Small.Mid.both_raised
