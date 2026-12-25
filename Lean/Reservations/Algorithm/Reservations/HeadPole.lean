import Reservations.ChildPrice

/-!
# The common-threshold pole inequality in Lemma `head:joint`

The head loss and continuing portion use the same threshold. In particular
the continuing portion is multiplied by F(min(e,r)), not by F(e)F(r).
Here e is the parent excess, r the child's excess and b its exterior mass.
The positive allowance p = (b−1−r/2)₊ pays for the two excess contributions
above b = 1. The proof uses the manuscript's exact rational constants.
-/

noncomputable section
namespace Reservations.HeadPole
open Column Child
set_option maxHeartbeats 4000000

abbrev headCoeff : ℝ := (mu:ℝ) * gamma
abbrev contCoeff : ℝ := (rho:ℝ) * gamma
abbrev pathCoeff : ℝ := (R:ℝ) / (2 * (theta:ℝ))
abbrev slope : ℝ := (phi:ℝ) - 1/2

theorem head_nn : 0 ≤ headCoeff := by
  exact_mod_cast (show (0:ℚ) ≤ mu * gamma by decide +kernel)
theorem cont_nn : 0 ≤ contCoeff := by
  exact_mod_cast (show (0:ℚ) ≤ rho * gamma by decide +kernel)
theorem toll_nn : 0 ≤ (cStar:ℝ) := by
  exact_mod_cast (show (0:ℚ) ≤ cStar by decide +kernel)
theorem price_nn : 0 ≤ (R:ℝ) := by
  exact_mod_cast (show (0:ℚ) ≤ R by decide +kernel)
theorem gamma_nn : 0 ≤ (gamma:ℝ) := by
  exact_mod_cast (show (0:ℚ) ≤ gamma by decide +kernel)
theorem slope_nn : 0 ≤ slope := by
  norm_num [slope,phi]
theorem fixed_nn : 0 ≤ (fixed:ℝ) := by norm_num [fixed]

theorem strong_price : headCoeff + contCoeff ≤ (R:ℝ) := by
  exact_mod_cast (show mu * gamma + rho * gamma ≤ R by decide +kernel)

theorem slack_low :
    0.0091 * (0.30 * headCoeff + (cStar:ℝ) * slope / 2) ≤ 0.09 * contCoeff := by
  have h := (Rat.cast_le (K := ℝ)).mpr (show
    (0.0091:ℚ) * (0.30 * (mu*gamma) + cStar*(phi-1/2)/2) ≤ 0.09 * (rho*gamma)
      by decide +kernel)
  push_cast at h
  exact h

theorem slack_upper :
    1.25 * (cStar:ℝ) * (fixed:ℝ) + headCoeff * 0.0091 ≤ contCoeff := by
  have h := (Rat.cast_le (K := ℝ)).mpr (show
    (1.25:ℚ) * cStar * fixed + (mu*gamma) * 0.0091 ≤ rho*gamma by decide +kernel)
  push_cast at h
  exact h

theorem slack_mixed :
    headCoeff + contCoeff/2 + 0.04*(cStar:ℝ) + contCoeff/0.04 ≤ pathCoeff := by
  have h := (Rat.cast_le (K := ℝ)).mpr (show
    mu*gamma + (rho*gamma)/2 + 0.04*cStar + (rho*gamma)/0.04 ≤ R/(2*theta) by decide +kernel)
  push_cast at h
  exact h

/-- Missing exterior capacity below one and the positive reserve above one. -/
def unused (b : ℝ) := max 0 (1-b)
def reserve (r b : ℝ) := max (b-1-r/2) 0

/-- The additional price j_v in §8. -/
def extra (e r b : ℝ) :=
  if 0.0091 < r then r-0.0091/2 else if b < 0.91 then r/2
  else max ((0.122 + unused b)*r) (b-1-e/2)

/-- This bounds the small toll for candidates and also for children
that pay zero. -/
def surcharge (r b : ℝ) := min slope (2.5 * unused b) * min r (fixed:ℝ) / 2

theorem F_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ distribution r :=
  le_min zero_le_one (by linarith)
theorem F_le (r : ℝ) : distribution r ≤ 1 := min_le_left _ _
theorem F_min (e r : ℝ) : distribution (min e r) ≤ distribution r :=
  min_le_min_left _ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
theorem F_low {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 0.0091) :
    r ≤ 0.0091 * distribution r := by
  unfold distribution
  rcases le_total 1 (154*r) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem F_fixed {r : ℝ} (hr : 0 ≤ r) : min r (fixed:ℝ) ≤ (fixed:ℝ) * distribution r := by
  unfold distribution
  have hf : (fixed:ℝ) = 0.00909977 := by norm_num [fixed]
  rw [hf]
  rcases le_total 1 (154*r) with h|h
  · rw [min_eq_left h,mul_one]
    exact min_le_right _ _
  · rw [min_eq_right h]
    exact (min_le_left _ _).trans (by linarith)

theorem extra_nn {r : ℝ} (hr : 0 ≤ r) (e b : ℝ) : 0 ≤ extra e r b := by
  unfold extra
  have hu : 0 ≤ unused b := le_max_left _ _
  split_ifs with h h'
  · linarith
  · linarith
  · exact le_max_of_le_left (mul_nonneg (by linarith) hr)

theorem unused_nn (b : ℝ) : 0 ≤ unused b := le_max_left _ _
theorem reserve_nn (r b : ℝ) : 0 ≤ reserve r b := le_max_right _ _

theorem surcharge_nn {r : ℝ} (hr : 0 ≤ r) (b : ℝ) : 0 ≤ surcharge r b :=
  div_nonneg (mul_nonneg (le_min slope_nn (mul_nonneg (by norm_num) (unused_nn b)))
    (le_min hr fixed_nn)) zero_le_two

theorem surcharge_cap {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    surcharge r b ≤ 1.25 * (fixed:ℝ) * unused b * distribution r := by
  have H := mul_le_mul (min_le_right slope (2.5 * unused b)) (F_fixed hr)
    (le_min hr fixed_nn) (mul_nonneg (by norm_num) (unused_nn b))
  unfold surcharge
  linarith

theorem surcharge_linear {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    surcharge r b ≤ slope*r/2 := by
  unfold surcharge
  exact div_le_div_of_nonneg_right
    (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hr fixed_nn) slope_nn)
    zero_le_two

/-- Bounding the part of j_v that depends jointly on r and e. -/
theorem hinge {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (hs : r ≤ 0.0091) :
    (r-e)/2 * distribution e ≤ 0.20*r := by
  rcases le_total r e with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : (r-e)/2 ≤ 0) (F_nn he)).trans
      (by linarith)
  have hh := mul_le_mul_of_nonneg_left (show distribution e ≤ 154*e from min_le_right _ _)
    (show 0 ≤ (r-e)/2 by linarith)
  nlinarith only [hh,sq_nonneg (r-2*e),mul_nonneg hr (sub_nonneg.mpr hs),hr]

/-- At large exterior mass, the head charge in excess of the pole price
uses at most σ₀ times unused capacity and one copy of the reserve. -/
theorem above {e r b : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (h : 0.0091 < r ∨ 0.91 ≤ b) :
    extra e r b * distribution e ≤ pole r + reserve r b + 0.0091 * unused b * distribution r := by
  have hU := unused_nn b
  have hP := reserve_nn r b
  have up : 0 ≤ 0.0091 * unused b * distribution r :=
    mul_nonneg (mul_nonneg (by norm_num) hU) (F_nn hr)
  rcases lt_or_ge 0.0091 r with hs|hs
  · have hf := mul_le_mul_of_nonneg_left (F_le e) (extra_nn hr e b)
    rw [extra,ite_eq_left hs] at hf
    rw [extra,ite_eq_left hs,pole,ite_eq_right (not_le.mpr hs)]
    linarith only [hf,hP,up]
  have hb : 0.91 ≤ b := h.resolve_left (not_lt.mpr hs)
  rw [pole,ite_eq_left hs,extra,ite_eq_right (not_lt.mpr hs),ite_eq_right (not_lt.mpr hb)]
  rcases le_total (b-1-e/2) ((0.122+unused b)*r) with h1|h1
  · rw [max_eq_left h1]
    have H := mul_le_mul_of_nonneg_left (F_le e)
      (mul_nonneg (show 0 ≤ 0.122 + unused b by linarith) hr)
    have H' := mul_le_mul_of_nonneg_left (F_low hr hs) hU
    linarith only [hr,hP,H,H']
  · rw [max_eq_right h1]
    have hp : b-1-r/2 ≤ reserve r b := le_max_left _ _
    have H := mul_le_mul_of_nonneg_right hp (F_nn he)
    have H' := mul_le_mul_of_nonneg_left (F_le e) hP
    linarith only [hinge hr he hs,H,H',up]

/-- The two charges that draw on slack in the continuation term. -/
theorem slack {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (b : ℝ) :
    headCoeff * (extra e r b * distribution e) + (cStar:ℝ)*surcharge r b ≤
      headCoeff * (pole r + reserve r b) + contCoeff * unused b * distribution r := by
  by_cases h : 0.0091 < r ∨ 0.91 ≤ b
  · have hs := mul_le_mul_of_nonneg_left (above he hr h) head_nn
    have ht := mul_le_mul_of_nonneg_left (surcharge_cap hr b) toll_nn
    have hd := mul_le_mul_of_nonneg_right slack_upper (mul_nonneg (unused_nn b) (F_nn hr))
    linarith only [hs,ht,hd]
  push Not at h
  have h1 := mul_le_mul_of_nonneg_left (F_le e) (extra_nn hr e b)
  have h2 := mul_le_mul_of_nonneg_left h1 head_nn
  have h3 := mul_le_mul_of_nonneg_left (surcharge_linear hr b) toll_nn
  have h4 := mul_le_mul_of_nonneg_right slack_low (F_nn hr)
  have h5 := mul_le_mul_of_nonneg_left (F_low hr h.1) (show
      0 ≤ 0.30 * headCoeff + (cStar:ℝ) * slope / 2 by
        exact add_nonneg (mul_nonneg (by norm_num) head_nn)
          (div_nonneg (mul_nonneg toll_nn slope_nn) zero_le_two))
  have h6 := mul_le_mul_of_nonneg_left (show 0.09 ≤ unused b from
    le_max_of_le_right (by linarith [h.2])) (mul_nonneg cont_nn (F_nn hr))
  have h7 := mul_nonneg head_nn (reserve_nn r b)
  rw [extra,ite_eq_right (not_lt.mpr h.1),ite_eq_left h.2] at h2
  rw [extra,ite_eq_right (not_lt.mpr h.1),ite_eq_left h.2,pole,ite_eq_left h.1]
  linarith only [h2,h3,h4,h5,h6,h7]

theorem continuation {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (e : ℝ) :
    b * distribution (min e r) + unused b * distribution r ≤
      (1+r/2) * distribution r + reserve r b := by
  have h1 := mul_le_mul_of_nonneg_left (F_min e r) hb
  have h2 : b + unused b ≤ 1 + r/2 + reserve r b := by
    unfold unused reserve
    grind
  have h3 := mul_le_mul_of_nonneg_right h2 (F_nn hr)
  have h4 := mul_le_mul_of_nonneg_left (F_le r) (reserve_nn r b)
  linarith only [h1,h3,h4]

/-- **Equation `head:pole`**, including zero excess and with the paper's
second formula for the pole price above 0.0091. -/
theorem pole_price {e r b : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    headCoeff * extra e r b * distribution e + contCoeff * b * distribution (min e r) -
      (R:ℝ) * reserve r b + (cStar:ℝ) * surcharge r b ≤
      headCoeff * pole r + contCoeff * (1+r/2) * distribution r := by
  have h1 := slack he hr b
  have h2 := mul_le_mul_of_nonneg_left (continuation hr hb e) cont_nn
  have h3 := mul_le_mul_of_nonneg_right strong_price (reserve_nn r b)
  linarith only [h1,h2,h3]

/-- Candidate mixed estimates may involve the extra toll when
0.45 < b < 0.86. This upper bound is also valid when no extra toll is used. -/
def mixed (r b : ℝ) : ℝ :=
  if 0.45 < b ∧ b < 0.86 then 0.04 * max 0 (r-0.02) else 0

theorem first_joint {r : ℝ} (hr : 0 ≤ r) (hy : r ≤ (y:ℝ)) :
    headCoeff * pole r + contCoeff * (1+r/2) * distribution r ≤ joint r := by
  rw [Child.joint,ite_eq_left hy, Child.choice]
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  have h := mul_le_mul_of_nonneg_left (F_le r) (mul_nonneg cont_nn hr)
  unfold headCoeff contCoeff at *
  linarith only [h]

theorem second_joint {r : ℝ} (hy : r ≤ (y:ℝ)) :
    pathCoeff * r + contCoeff * distribution r / 2 ≤ joint r := by
  rw [Child.joint,ite_eq_left hy,Child.choice]
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  unfold contCoeff pathCoeff
  linarith

theorem mixed_joint {r : ℝ} (h : 0.02 < r) (hy : r ≤ (y:ℝ)) :
    headCoeff * pole r + contCoeff * (1+r/2) * distribution r +
      (cStar:ℝ) * (0.04 * max 0 (r-0.02)) ≤ joint r := by
  have hr : 0 ≤ r := by linarith
  have ha := mul_le_mul_of_nonneg_left (show pole r ≤ r by
    unfold pole; split <;> linarith) head_nn
  have hb := mul_le_mul_of_nonneg_left (F_le r) (mul_nonneg cont_nn hr)
  have hc := mul_le_mul_of_nonneg_left (F_le r) cont_nn
  have hd := mul_le_mul_of_nonneg_right slack_mixed hr
  rw [show contCoeff / 0.04 = 25 * contCoeff by ring] at hd
  have he := mul_le_mul_of_nonneg_left (show 0.02 ≤ r from h.le) cont_nn
  have hf := mul_le_mul_of_nonneg_left (show max 0 (r-0.02) ≤ r by
    exact max_le hr (by linarith)) toll_nn
  linarith only [ha,hb,hc,hd,he,hf,second_joint hy]

/-- The b > 1/2 branch of Lemma `head:joint`. -/
theorem large_pole {e r b : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hb : 0 ≤ b) (hy : r ≤ (y:ℝ)) :
    headCoeff * extra e r b * distribution e + contCoeff * b * distribution (min e r) -
      (R:ℝ) * reserve r b + (cStar:ℝ) * (surcharge r b + mixed r b) ≤ joint r := by
  have hp := pole_price he hr hb
  unfold mixed
  split
  · rcases le_or_gt r 0.02 with h|h
    · rw [max_eq_left (show r-0.02 ≤ 0 by linarith),mul_zero,add_zero]
      exact hp.trans (first_joint hr hy)
    · linarith only [hp,mixed_joint h hy]
  · rw [add_zero]
    exact hp.trans (first_joint hr hy)

end Reservations.HeadPole
