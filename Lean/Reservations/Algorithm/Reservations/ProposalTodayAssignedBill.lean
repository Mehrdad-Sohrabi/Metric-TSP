import Reservations.ProposalTodayAssignedBase
import Reservations.ProposalTodayAssignedMotion

/-! # The full I-side bill after restoring the multiplier -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
set_option maxHeartbeats 6200000
set_option maxRecDepth 14000
variable {l e q c η f A B u v m w r ξ T : ℝ} (D : Model l e q c η f A B)
include D

theorem Model.restore (hm : e/2 < m) (hv : cut l ≤ v) (hu : v ≤ u) (hi : u ≤ 1/2)
    (hw : u-0.12*e ≤ w) (hr : r ≤ w + 2*(u-v))
    (H : m-e/2 ≤ scale q e*c*r*mult l v*((v-e)*(h m+h (1-v-e/2)))) :
    m-e/2 ≤ scale q e*w*mult l u*((u-e)*(h m+h (1-u-e/2))) := by
  obtain ⟨a,b,sl,ha,hb⟩ := D.slopes_exist hv (hu.trans hi)
  have hv' := D.top.1.trans_le hv
  let P := v-0.12*e
  let z := (u-v)/P
  have hp : 0 < P := by unfold P;linarith only [hv',D.nn]
  have hn : 0 ≤ z := div_nonneg (sub_nonneg.mpr hu) hp.le
  have eq : z*P = u-v := div_mul_cancel₀ _ hp.ne'
  have w₀ : 0 < w := by unfold P at hp;linarith only [hp,hu,hw]
  have h₁ := sl.pay hn hp (show P*(1+z) ≤ w by
    rw [mul_add,mul_one,mul_comm P z,eq];unfold P;linarith only [hw])
    (show r ≤ w+2*z*P by rw [mul_assoc,eq];exact hr)
  have h₂ := D.increase_mult hv hu hn eq hb
  have hm' : 0 ≤ m := by linarith only [hm,D.nn]
  have h₃ := D.increase_pair hm' hv hu hi hn eq ha
  have pos := D.scale_pos
  have hp' := D.mult_pos v
  have np := add_nonneg (h_nn hm') (h_nn (show 0 ≤ 1-v-e/2 by linarith only [D.hi,hu,hi]))
  have vp := mul_nonneg (sub_nonneg.mpr hv'.le) np
  have nn := sl.nonneg
  have nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ 1+r*z :=
    add_nonneg zero_le_one (mul_nonneg hr hn)
  let S := (v-e)*(h m+h (1-v-e/2))
  refine H.trans ?_
  calc
    scale q e*c*r*mult l v*S = scale q e*(c*r)*mult l v*S := by ring
    _ ≤ scale q e*((1+a*z)*(1+b*z)*w)*mult l v*S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ pos.le) hp'.le) vp
    _ = scale q e*w*((1+b*z)*mult l v)*((1+a*z)*S) := by ring
    _ ≤ scale q e*w*mult l u*((u-e)*(h m+h (1-u-e/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₂ (mul_pos pos w₀).le) h₃
        (mul_nonneg (nonneg a nn.1) vp) (mul_pos (mul_pos pos w₀) (D.mult_pos u)).le

theorem Model.width (hm : e/2 < m) (hu : m+e/2 ≤ u) (hi : u ≤ 1/2)
    (hw : u-0.12*e ≤ w) (hw' : lower e (weight m) m u ≤ w) :
    m-e/2 ≤ scale q e*w*mult l u*((u-e)*(h m+h (1-u-e/2))) := by
  have h0 : 0 ≤ m := by linarith only [D.nn,hm]
  rcases le_or_gt u (cut l) with h1|h1
  · have hh := D.before hm hu h1
    rw [D.mult_before h1,mul_one]
    refine hh.bound.trans ?_
    rw [mul_assoc _ (u-e),mul_assoc (scale q e) c]
    have hw'' := (mul_le_of_le_one_left hh.w0.le D.cost.2).trans hw'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw'' D.scale_pos.le)
      (mul_nonneg hh.b0.le (add_nonneg (h_nn h0) (h_nn (by linarith only [hi,D.hi]))))
  rcases le_or_gt (m+e/2) (cut l) with h2|h2
  · have hh := D.tip hm (by unfold peak;linarith)
    refine D.restore (v:=cut l) (r:=lower e (weight m) m (cut l))
      hm le_rfl h1.le hi hw ?_ ?_
    · unfold lower at hw' ⊢;linarith only [hw']
    rw [D.mult_before le_rfl,mul_one,← mul_assoc]
    exact hh.bound
  have hh := D.zero_right (show peak l e ≤ m by unfold peak;linarith) (hu.trans hi)
  refine D.restore (v:=m+e/2) (r:=first e (weight m) (m+e/2))
    hm h2.le hu hi hw ?_ ?_
  · unfold first;unfold lower at hw';linarith only [hw']
  rw [show m+e/2-e = m-e/2 by ring,show 1-(m+e/2)-e/2 = 1-m-e by ring]
  exact (show m-e/2 = 1*(m-e/2) by ring).le.trans
    ((mul_le_mul_of_nonneg_right hh.bound (sub_nonneg.mpr hm.le)).trans_eq (by ring))

theorem Model.sideI (hξ : ξ ≤ 0.12) (hu : e < u) (hi : u ≤ 1/2)
    (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ q * priceI e u T ξ * mult l u := by
  let m := u-T-e/2
  have hm : e/2 < m := by unfold m;linarith
  let w := max (lower e (weight m) m u) (upper e (weight m) u ξ)
  have wn : 0 ≤ weight m := by unfold weight;split_ifs <;> norm_num
  have hw : u-0.12*e ≤ w := by
    apply le_trans _ (le_max_right _ _)
    unfold upper
    linarith only [mul_le_mul_of_nonneg_right hξ D.nn,mul_nonneg wn D.nn]
  have hh := D.width hm (show m+e/2 ≤ u by unfold m;linarith) hi hw (le_max_left _ _)
  have hl' : firstW e 0 u 0 T (weight m) = lower e (weight m) m u := by
    unfold firstW baseW lower m
    ring
  have hr' : secondW e u (1/2-ξ) (weight m) = upper e (weight m) u ξ := by
    unfold secondW upper;ring
  have hp : 0 ≤ prob e 0 := by unfold prob;linarith only [D.hi]
  have hd := sub_pos.mpr ((div_lt_one (sub_pos.mpr hu)).mpr hl)
  dsimp only [priceI,factor]
  rw [hl',hr',← mul_max_of_nonneg _ _ hp,mul_div_assoc',div_mul_eq_mul_div,
    le_div_iff₀ hd,one_mul]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
  rw [show u-e-T = m-e/2 by unfold m;ring]
  refine hh.trans_eq ?_
  unfold scale w m prob
  ring

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Model.sideI
