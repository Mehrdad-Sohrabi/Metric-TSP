import Reservations.HeadPole

/-!
# The complete local inequality of Lemma `head:joint`

The bound is the existing `Child.joint`. Here `allow` and `penalty` are the
two path terms, and `supplement` is H′. The bound pays the exterior tolls
d⁺ and the mixed extra toll when applicable, after separating the fixed
linear toll as in the manuscript. It also includes the saved amount for
y < r ≤ 2.
-/
noncomputable section
namespace Reservations.HeadPole
open Column Child
open scoped Classical
set_option maxHeartbeats 4000000

def allow (r b : ℝ) (art : Prop) : ℝ :=
  if r ≤ (y:ℝ) then
    if b ≤ (theta:ℝ) then r / (2 * theta) else if b ≤ 1/2 then r/2 else 0
  else if art then 1-min 1 b/2 else max (1-b) 0

def penalty (r b : ℝ) : ℝ := if r ≤ (y:ℝ) then reserve r b else 0

def supplement (e r b : ℝ) (art : Prop) : ℝ :=
  if art then 0 else if r ≤ (y:ℝ) then
    if 1/2 < b then extra e r b else 0
  else min b (1/2)

def deductions (r b : ℝ) : ℝ :=
  if r ≤ (y:ℝ) then surcharge r b + mixed r b else 0

def saved (r b : ℝ) : ℝ :=
  if (y:ℝ) < r ∧ r ≤ 2 then if b ≤ 1 then (gamma:ℝ)*b else 0.7115*(gamma:ℝ)
  else 0

def cost (e r b : ℝ) (art : Prop) : ℝ :=
  (R:ℝ) * (allow r b art - penalty r b) + headCoeff * supplement e r b art * distribution e +
    contCoeff*b*distribution (min e r) + (cStar:ℝ) * deductions r b

theorem theta_cut : (theta:ℝ) < 0.45 := by norm_num [theta]

theorem low_budget :
    (cStar:ℝ) * (slope * (fixed:ℝ) / 2) ≤ (1/2 - (theta:ℝ))*contCoeff := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (show
    cStar * ((phi-1/2)*fixed/2) ≤ (1/2-theta)*(rho*gamma) by decide +kernel)
  push_cast at h
  exact h

theorem middle_budget :
    (cStar:ℝ) * (slope/2 + 0.04) ≤ pathCoeff - (R:ℝ)/2 := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (show
    cStar * ((phi-1/2)/2 + 0.04) ≤ R/(2*theta) - R/2 by decide +kernel)
  push_cast at h
  exact h

theorem pay_small {r b : ℝ} (hr : 0 ≤ r) (hb : b ≤ (theta:ℝ)) :
    (cStar:ℝ) * (surcharge r b + mixed r b) ≤
      (1/2 - (theta:ℝ))*contCoeff*distribution r := by
  have he : mixed r b = 0 := ite_eq_right (fun h => (not_lt.mpr (hb.trans theta_cut.le)) h.1)
  rw [he,add_zero]
  have h1 := mul_le_mul (min_le_left slope (2.5*unused b)) (F_fixed hr)
    (le_min hr fixed_nn) slope_nn
  have h2 := mul_le_mul_of_nonneg_left h1 toll_nn
  have h3 := mul_le_mul_of_nonneg_right low_budget (F_nn hr)
  unfold surcharge
  linarith only [h2,h3]

theorem pay_middle {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    (cStar:ℝ) * (surcharge r b + mixed r b) ≤ (pathCoeff - (R:ℝ)/2)*r := by
  have h1 : mixed r b ≤ 0.04*r := by
    unfold mixed
    split
    · exact mul_le_mul_of_nonneg_left (max_le hr (by linarith)) (by norm_num)
    · linarith
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (surcharge_linear hr b) h1) toll_nn
  linarith only [h2,mul_le_mul_of_nonneg_right middle_budget hr]

theorem cont_le {e r b t : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : b ≤ t) :
    contCoeff*b*distribution (min e r) ≤ contCoeff*t*distribution r :=
  (mul_le_mul_of_nonneg_left (F_min e r) (mul_nonneg cont_nn hb)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht cont_nn) (F_nn hr))

theorem small_joint {e r b : ℝ} (art : Prop)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hb : 0 ≤ b) (hy : r ≤ (y:ℝ)) :
    cost e r b art ≤ Child.joint r := by
  have hp := mul_nonneg price_nn (reserve_nn r b)
  simp only [cost,allow,penalty,supplement,deductions,hy,↓reduceIte]
  rcases le_or_gt b (1/2) with hb'|hb'
  · rw [ite_eq_right (not_lt.mpr hb'), show (if art then (0:ℝ) else 0) = 0 by split <;> rfl]
    rcases le_or_gt b (theta:ℝ) with ht|ht
    · rw [ite_eq_left ht]
      have hc := cont_le (e:=e) hr hb ht
      have hc' := pay_small hr ht
      have hpath : (R:ℝ) * (r/(2*theta)) = pathCoeff * r := by unfold pathCoeff; ring
      linarith only [hc,hc',hp,hpath,second_joint hy]
    · rw [ite_eq_right (not_le.mpr ht),ite_eq_left hb']
      linarith only [cont_le (e:=e) hr hb hb',pay_middle hr b,hp,second_joint hy]
  have ht : (theta:ℝ) < b := by linarith [theta_cut]
  rw [ite_eq_right (not_le.mpr ht),ite_eq_right (not_le.mpr hb'),ite_eq_left hb']
  have h : (if art then 0 else extra e r b) ≤ extra e r b := by
    split
    · exact extra_nn hr e b
    · exact le_rfl
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h head_nn) (F_nn he)
  linarith only [large_pole he hr hb hy,h']

theorem art_budget : (gamma:ℝ) ≤ (R:ℝ)/2-contCoeff := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (show gamma ≤ R/2-rho*gamma by decide +kernel)
  push_cast at h
  exact h
theorem other_budget : (gamma:ℝ) ≤ (R:ℝ)-headCoeff-contCoeff := by
  exact_mod_cast (show gamma ≤ R-mu*gamma-rho*gamma by decide +kernel)
theorem big_budget : 6 * contCoeff ≤ (R:ℝ) / 2 := by
  exact_mod_cast (show 6*(rho*gamma) ≤ R/2 by decide +kernel)
theorem slack_budget : 0.7115 * (gamma:ℝ) ≤ (R:ℝ)/2 - 4*contCoeff := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (show 0.7115*gamma ≤ R/2-4*(rho*gamma) by decide +kernel)
  push_cast at h
  exact h
theorem rate_budget : contCoeff ≤ headCoeff / 2 := by
  exact_mod_cast (show rho*gamma ≤ mu*gamma/2 by decide +kernel)

theorem big_before {e r b : ℝ} (art : Prop)
    (hb : 0 ≤ b) (hy : (y:ℝ) < r) :
    cost e r b art ≤
      (if b ≤ 1 then (R:ℝ) - gamma * b else (R:ℝ) / 2 + contCoeff * b) := by
  have h1 := mul_le_mul_of_nonneg_left (F_le (min e r)) (mul_nonneg cont_nn hb)
  have h2 := mul_le_mul_of_nonneg_left (F_le e)
    (mul_nonneg head_nn (le_min hb (by norm_num : (0:ℝ) ≤ 1/2)))
  have h3 := mul_le_mul_of_nonneg_left (min_le_left b (1/2)) head_nn
  have h4 := mul_le_mul_of_nonneg_left (min_le_right b (1/2)) head_nn
  simp only [cost,allow,penalty,supplement,deductions,not_le.mpr hy,↓reduceIte]
  rcases le_or_gt b 1 with h|h
  · rw [ite_eq_left h,min_eq_right h,max_eq_left (by linarith : 0 ≤ 1-b)]
    by_cases h' : art
    · simp only [h',↓reduceIte]
      linarith only [h1,mul_le_mul_of_nonneg_right art_budget hb]
    · simp only [h',↓reduceIte]
      linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right other_budget hb]
  · rw [ite_eq_right (not_le.mpr h),min_eq_left h.le,max_eq_right (by linarith : 1-b ≤ 0)]
    by_cases h' : art
    · simp only [h',↓reduceIte]
      linarith only [h1]
    · simp only [h',↓reduceIte]
      linarith only [h1,h2,h4,strong_price,cont_nn]

theorem big_joint {e r b : ℝ} (art : Prop) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hy : (y:ℝ) < r) (hc : b ≤ 2 + r) :
    cost e r b art + saved r b ≤ Child.joint r := by
  have hp := big_before (e:=e) art hb hy
  rw [Child.joint,ite_eq_right (not_le.mpr hy)]
  simp only [saved,hy,true_and]
  rcases le_or_gt b 1 with hw|hw
  · rw [ite_eq_left hw] at hp ⊢
    have h0 : 0 ≤ (mu:ℝ) := by norm_num [mu,rho]
    have h1 : 0 ≤ (rho:ℝ) := by norm_num [rho]
    have h2 := mul_nonneg gamma_nn
      (add_nonneg (div_nonneg (mul_nonneg h0 hr) zero_le_two) h1)
    split_ifs <;> linarith only [hp,h2,mul_nonneg gamma_nn hb]
  · rw [ite_eq_right (not_le.mpr hw)] at hp ⊢
    rcases le_or_gt r 2 with h|h
    · rw [ite_eq_left h,ite_eq_left (by linarith : r ≤ 4)]
      linarith only [hp,slack_budget,mul_le_mul_of_nonneg_left (hc.trans
        (by linarith : 2+r ≤ 4)) cont_nn]
    rw [ite_eq_right (not_le.mpr h)]
    rcases le_or_gt r 4 with h'|h'
    · rw [ite_eq_left h']
      linarith only [hp,big_budget,mul_le_mul_of_nonneg_left (hc.trans
        (by linarith : 2+r ≤ 6)) cont_nn]
    rw [ite_eq_right (not_le.mpr h')]
    have hC := mul_le_mul_of_nonneg_left hc cont_nn
    have hD := mul_le_mul_of_nonneg_right rate_budget hr
    unfold contCoeff headCoeff at *
    linarith only [hp,hC,hD,art_budget,gamma_nn]

/-- **Lemma `head:joint`, local scalar form with the surplus retained.** -/
theorem joint_estimate {e r b : ℝ} (art : Prop) (he : 0 ≤ e)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : b ≤ 2 + r) :
    cost e r b art + saved r b ≤ Child.joint r := by
  rcases le_or_gt r (y:ℝ) with h|h
  · rw [saved,ite_eq_right (fun h' => (not_lt.mpr h) h'.1),add_zero]
    exact small_joint art he hr hb h
  exact big_joint art hr hb h hc

end Reservations.HeadPole
