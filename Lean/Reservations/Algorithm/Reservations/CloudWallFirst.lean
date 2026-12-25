import Reservations.CloudWallScalar
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, first witness case for the middle-excess poles, including the loss of usable witness mass. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

variable {e a j u l t z m M : ℝ} {v w : Pole} (D : Data e a j u l t z v w)
  (B : CaseI e a u l v w) (em : m = u-total v w-(e+a)/4)
  (eM : M = 0.5-t+total v w-(e-a)/4)

include D em in
theorem m_range : 0 ≤ m ∧ m ≤ 1-e := by
  have p := D.price
  unfold target at p
  constructor
  · linarith only [p,em,D.share,D.upper,D.left.j_nn,D.right.j_nn,D.cap,D.witness,D.j0]
  · linarith only [em,D.share_max,D.a0,D.cap,total_nn v w]

include D B em in
theorem single_min : h m ≤ v.p.single := by
  refine clamp (by linarith only [D.low]) (m_range D em).2 ?_ D.left.massBound
  have ho := D.left.outside
  have hw := v.top_lower
  unfold Pole.y at ho
  unfold Pole.w at hw
  unfold total at em
  linarith only [em,hw,w.top_nn,ho,D.bigI,B.qw]

include D B eM in
theorem body_min : 0.990 * max 0 (M-l) ≤ v.p.inside * max 0 v.saving := by
  have p := D.price
  unfold target at p
  have saved : M-l+v.z e ≤ v.saving := by
    unfold Pole.z Pole.saving
    linarith only [p,D.share,D.H_min,B.qv,eM,D.right.j_nn]
  rcases le_total (M-l) 0 with h₀|h₀
  · rw [max_eq_left h₀,mul_zero]
    exact mul_nonneg D.inside_nn (le_max_left _ _)
  rw [max_eq_right h₀]
  have r : 0 ≤ 1-0.008-M+l-v.z e := by
    linarith only [p,D.left.j_nn,D.right.j_nn,D.z_max,D.cap,D.l0,eM,
      D.witness,D.j0,D.zt,D.upper]
  have pos := D.left.z_nn
  refine le_trans ?_ (mul_le_mul D.inside (saved.trans (le_max_right _ _))
    (add_nonneg h₀ pos) D.inside_nn)
  linarith only [mul_nonneg pos r,h₀]

include D B em eM in
theorem first_term : 0.990 * max 0 (M-l) * h m * w.p.link ≤ v.term w := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (body_min D B eM) (single_min D B em) (h_nn (m_range D em).1)
      (mul_nonneg D.inside_nn (le_max_left _ _))) D.right.link0) ?_
  unfold Pole.term Rate.term
  exact le_of_eq (by ring)

include D B em eM in
theorem first_both : (1-e) * (0.990 * max 0 (M-l) * h m * (2*u)) ≤ fullTerm e a v w := by
  have h₁ := first_term D B em eM
  have h₂ := first_term D.swap B.swap (m:=m) (M:=M)
    (by rw [total_swap]; exact em) (by rw [total_swap]; exact eM)
  have d : 2*u ≤ w.p.link + v.p.link := by
    have L := D.links
    unfold Pole.σ at L
    linarith only [L,B.qv,B.qw]
  have f := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.990)
    (le_max_left 0 (M-l))) (h_nn (m_range D em).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.prob_min (add_nonneg D.term_nn D.swap.term_nn))
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left d f) ?_)
    (show 0 ≤ 1-e by linarith only [D.cap])
  rw [mul_add]
  exact add_le_add h₁ h₂

include D B em eM in
theorem first_restore :
    3.41040 * (1-e) * (0.990 * M * h m * (2*u)) ≤ (Column.K:ℝ) * fullTerm e a v w + l := by
  let C := 3.41040 * (1-e) * 0.990 * h m * (2*u)
  have ec : 0 ≤ 1-e := by linarith only [D.cap]
  have uc : 0 ≤ 2*u := by linarith only [D.share_min]
  have mc := h_nn (m_range D em).1
  have cn : 0 ≤ C := by unfold C; positivity
  have cs : C ≤ 1 := by
    refine le_trans (b:=3.41040 * 0.718 * 0.990 * 0.369 * 1) ?_ (by norm_num)
    unfold C
    gcongr
    · linarith only [D.low]
    · exact h_bound m
    · linarith only [D.share_max]
  have h₁ : C * max 0 (M-l) ≤ (Column.K:ℝ) * fullTerm e a v w := by
    refine le_trans ?_ D.price_scale
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (first_both D B em eM) (by norm_num))
    unfold C
    exact le_of_eq (by ring)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right 0 (M-l)) cn
  have h₃ := mul_le_mul_of_nonneg_right cs D.l0
  rw [show 3.41040 * (1-e) * (0.990 * M * h m * (2*u)) = C*M by unfold C; ring]
  linarith only [h₁,h₂,h₃]

include D em eM in
theorem first_product : (U e-t)*u ≤ M*m := by
  let T := total v w
  have hT : 0 ≤ T := total_nn _ _
  have Tz : T ≤ z := by
    have p := D.price
    unfold target at p
    unfold T
    linarith only [p,D.left.j_nn,D.right.j_nn]
  have ha : 0 ≤ e-a := by linarith only [D.witness,D.j0]
  have hb : 0 ≤ e+a := by linarith only [D.low,D.a0]
  have hh : 0 ≤ (e-a)*(e+a)/16 + T*(e-a)/4 + (z-T)*(e+a)/4 + T*(z-T) := by
    have hz := sub_nonneg.mpr Tz
    positivity
  rw [eM,em,D.share]
  unfold T at hh
  unfold U
  linarith only [hh]

include D em eM in
theorem first_law : (1-e/2)^2 * (U e-t) * h u ≤ (1-e) * M * h m := by
  have ht : 0 ≤ U e-t := by unfold U; linarith only [D.cap,D.upper]
  have hu : 0 ≤ u := by linarith only [D.share_min]
  have he : 0 ≤ 1-e := by linarith only [D.cap]
  have hc : (1-e/2)^2 ≤ (1-e) * exp (u-m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) he)
    refine le_trans (b:=(1-e)*(1+e/4)) ?_ (mul_le_mul_of_nonneg_left ?_ he)
    · linarith only [mul_nonneg (show 0 ≤ e by linarith only [D.low])
        (show 0 ≤ 0.5-e by linarith only [D.cap])]
    linarith only [em,D.a0,total_nn v w]
  have r := mul_le_mul hc (first_product D em eM) (mul_nonneg ht hu)
    (mul_nonneg he (exp_pos _).le)
  have p := mul_le_mul_of_nonneg_right r (exp_pos (-u)).le
  rw [show (1-e) * exp (u-m) * (M*m) * exp (-u) = (1-e) * M * h m by
        rw [h,show -m=u-m+ -u by ring,exp_add]; ring] at p
  unfold h
  exact le_trans (le_of_eq (by ring)) p

include D B em eM in
theorem first_main : priceI e t - t ≤ (Column.K:ℝ) * fullTerm e a v w + l := by
  have ht : 0 ≤ U e-t := by unfold U; linarith only [D.cap,D.upper]
  have he : 0 ≤ 1-e := by linarith only [D.cap]
  have hM : 0 ≤ M := by linarith only [eM,D.cap,D.a0,D.upper,total_nn v w]
  have hu : 0 ≤ 1-2*t := by linarith only [D.upper]
  have h₁ : 0.303 * (1-1.5*t) ≤ h u := by
    refine le_trans ?_ (chord D.share_min D.share_max)
    linarith only [D.share,D.z0]
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (sq_nonneg (1-e/2)) ht)).trans (first_law D em eM)
  have h₃ := mul_le_mul h₂ (show 1-2*t ≤ 2*u by linarith only [D.share,D.z0]) hu
    (mul_nonneg (mul_nonneg he hM) (h_nn (m_range D em).1))
  refine le_trans ?_ (first_restore D B em eM)
  unfold priceI K
  linarith only [h₃]

include D B in
theorem first : priceI e t - t ≤ (Column.K:ℝ) * fullTerm e a v w + l :=
  first_main D B rfl rfl

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.first
