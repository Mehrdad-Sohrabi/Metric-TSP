import Reservations.ProposalTaylor
import Reservations.ProposalScale
import Reservations.WallMiddleScore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, estimates for the singleton factor and the two-pole input in the middle interval. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

theorem chord {u : ℝ} (hl : 0.26 ≤ u) (hu : u ≤ 0.5) :
    0.303 * (1-1.5*(0.5-u)) ≤ h u := by
  let b := (u-0.26)*100/24
  have hb : 0 ≤ b := by unfold b; linarith
  have hc : 0 ≤ 1-b := by unfold b; linarith
  have c := h_concave.2 (show (0.26:ℝ) ∈ Set.Iic 1 by norm_num)
    (show (0.5:ℝ) ∈ Set.Iic 1 by norm_num) hc hb (by ring)
  simp only [smul_eq_mul] at c
  rw [show (1-b)*0.26 + b*0.5 = u by unfold b; ring] at c
  have a₀ : (0.199:ℝ) ≤ h 0.26 :=
    le_trans (by norm_num [h7,exp7]) (h7_lower (by norm_num))
  have a₁ : (0.303:ℝ) ≤ h 0.5 :=
    le_trans (by norm_num [h7,exp7]) (h7_lower (by norm_num))
  refine le_trans ?_ c
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a₀ hc)
    (mul_le_mul_of_nonneg_left a₁ hb))
  unfold b
  linarith

theorem h_bound (u : ℝ) : h u ≤ 0.369 := by
  refine (h_max u).trans ?_
  rw [h,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  linarith only [H]

theorem h_gain {u : ℝ} (hu : u ≤ 0.5) : h u + 0.0335 ≤ h (u+0.141) := by
  have h₁ : h 0.5 ≤ 0.3034 := by
    rw [h,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith only [H]
  have h₂ : (0.337:ℝ) ≤ h 0.641 :=
    le_trans (by norm_num [h7,exp7]) (h7_lower (by norm_num))
  by_cases hs : u+0.141 ≤ 0.5
  · have d := shift (m:=u) (M:=0.641) (t:=0.141) (by norm_num) (by norm_num) (by linarith)
    rw [show (0.641:ℝ)-0.141=0.5 by norm_num] at d
    linarith only [d,h₁,h₂]
  have d := shift (m:=u) (M:=0.641) (t:=0.5-u) (by norm_num) (by linarith) (by linarith)
  rw [show u+(0.5-u)=0.5 by ring,show 0.641-(0.5-u)=u+0.141 by ring] at d
  linarith only [d,h₁,h₂]

structure Data (e a j u l t z : ℝ) (v w : Pole) : Prop where
  low : 0.282 ≤ e
  cap : e ≤ 0.4
  a0 : 0 ≤ a
  j0 : 0 ≤ j
  witness : a+j ≤ e
  share : u = 0.5-t+z
  price : target e v w = z
  zt : z ≤ t
  upper : t ≤ 0.287
  highShare : 0.26 ≤ u
  left : PoleOK e j v
  right : PoleOK e j w
  leaks : v.lost + w.lost ≤ l
  links : v.σ + w.σ ≤ (e+a)/2
  exits : v.y + w.y - j/2 ≤ v.p.mass + w.p.mass
  bigI : v.q + w.q ≤ 1 + (e+a-j)/2
  bigY : v.y + w.y ≤ 1 + (e+j-a)/2

variable {e a j u l t z : ℝ} {v w : Pole} (D : Data e a j u l t z v w)

include D in
theorem Data.swap : Data e a j u l t z w v :=
  ⟨D.low,D.cap,D.a0,D.j0,D.witness,D.share,(target_swap _ _ _).trans D.price,D.zt,D.upper,D.highShare,
    D.right,D.left,(add_comm _ _).trans_le D.leaks,(add_comm _ _).trans_le D.links,
    by rw [add_comm w.y,add_comm w.p.mass]; exact D.exits,
    (add_comm _ _).trans_le D.bigI,(add_comm _ _).trans_le D.bigY⟩

include D
theorem Data.z0 : 0 ≤ z := by
  rw [← D.price]
  exact add_nonneg (total_nn _ _) (add_nonneg D.left.j_nn D.right.j_nn)

theorem Data.share_min : 0.26 ≤ u := D.highShare
theorem Data.share_max : u ≤ 0.5 := by linarith only [D.zt,D.share]
theorem Data.l0 : 0 ≤ l := by linarith only [D.left.L0,D.right.L0,D.leaks]
theorem Data.prob_min : 1-e ≤ prob e a := by
  unfold prob
  linarith only [D.witness,D.j0]
theorem Data.link_min : v.q - (e+a)/2 ≤ v.p.link := by
  have l := D.links
  have r := D.right.σ0
  unfold Pole.σ at l r
  linarith only [l,r]
theorem Data.H_min : v.q-l ≤ v.H := by
  have h := D.leaks
  have h₀ := D.right.L0
  unfold Pole.lost at h h₀
  linarith only [h,h₀]
theorem Data.z_max : v.z e ≤ z + e/2 := by
  have p := D.price
  unfold target total at p
  unfold Pole.z
  linarith only [p,D.right.j_nn,w.top_nn,v.top_lower]

theorem Data.inside : 1-0.008-v.z e ≤ v.p.inside := by
  have fee : v.r-v.j e ≤ 0.008 := by
    unfold Pole.j extra
    split_ifs with h b
    · linarith
    · linarith
    have hy := le_max_left ((0.122+unused v.b)*v.r) (v.b-1-e/2)
    linarith only [hy,h,mul_nonneg (show 0 ≤ unused v.b from v.top_nn) D.left.r0]
  unfold Pole.z Pole.w
  linarith only [D.left.inside,fee]

theorem Data.inside_nn : 0 ≤ v.p.inside := by
  linarith only [D.inside,D.z_max,D.zt,D.upper,D.cap]

theorem Data.term_nn : 0 ≤ v.term w := by
  exact mul_nonneg (mul_nonneg (mul_nonneg D.inside_nn D.right.link0) (h_nn D.left.mass0))
    (le_max_left _ _)

theorem Data.full_nn : 0 ≤ fullTerm e a v w :=
  mul_nonneg (by linarith only [D.prob_min,D.cap]) (add_nonneg D.term_nn D.swap.term_nn)

theorem Data.price_scale : 3.41040 * fullTerm e a v w ≤ (Column.K:ℝ) * fullTerm e a v w :=
  mul_le_mul_of_nonneg_right (by norm_num [Column.K]) D.full_nn

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.chord
#print axioms Reservations.Exterior.Proposals.Small.Mid.h_gain
#print axioms Reservations.Exterior.Proposals.Small.Mid.Data.price_scale
