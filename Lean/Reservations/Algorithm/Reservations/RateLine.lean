import Reservations.NonmixedActual

/-!
# A larger automatic range for the singleton endpoint test

The payment of either tariff is at most a common affine function of
the child mass. Tangents to the exponential compare this function to
the second-order inclusion-exclusion bound, allowing the sublist mean
to grow with the whole cut mean.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score Single
set_option maxHeartbeats 3300000
set_option maxRecDepth 4000

theorem payment_line {z e : ℝ} {m : Bool} (a : Admissible m e)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (menu m z e).S z ≤ 1.04-0.19*z := by
  have hl : 0.516*z ≤ e*z := mul_le_mul_of_nonneg_right (admissible_rate a).1 hz
  have hr (h : z ≤ 0.335) : ramp z/(1-z/2) ≤ 0.37*z := by
    rw [div_le_iff₀ (by linarith : 0 < 1-z/2)]
    have h1 : ramp z ≤ 0.30*z := by unfold ramp; split <;> norm_num <;> linarith
    linarith only [h1,hz,mul_le_mul_of_nonneg_left h hz]
  cases m
  · have hh : 0.53*z ≤ e*z := mul_le_mul_of_nonneg_right (a.2 rfl).1 hz
    simp only [menu,Bool.false_eq_true,ite_false,plainPlan]
    split
    · simp only [Tariff.S,upperSlope,rampRow,Score.psi]
      linarith [hr (by linarith)]
    split_ifs <;>
      norm_num [Tariff.S,upperSlope,Score.psi,flatRow,plainRow,lastRow,nonW] <;> linarith
  · simp only [menu,ite_true,mixedPlan]
    split
    · simp only [Tariff.S,upperSlope,rampRow,Score.psi]
      linarith [hr (by linarith)]
    split_ifs <;>
      norm_num [Tariff.S,upperSlope,Score.psi,flatRow,mixedRow,lastRow] <;> linarith

theorem menu_penalty {mix : Bool} {e z π ζ : ℝ} (a : Admissible mix e)
    (hz : 0 < z) (hz' : z ≤ 1) (ch : Chances z Λ π ζ) :
    0 ≤ (menu mix z e).K z := by
  let r := menu mix z e
  apply sub_nonneg.mpr
  rcases le_total z 0.934 with h|h
  · have hh : Priced z Λ ρ r.β r.γ r.t r.w π ζ r.u r.v r.c := plan_valid a hz h ch
    exact hh.diff
  · obtain ⟨hl,hl',hr,_⟩ := parameter_bounds
    obtain ⟨h1,h2,_⟩ := strong_fields mix z e h a.1 a.2
    obtain ⟨h3,h4,_⟩ := fields mix z e a.1
    rw [h2,h3,h4]
    exact (price_strong h1 h hz' hr hl hl' ch).diff

theorem exp85 : (0.427:ℝ) ≤ Real.exp (-0.85) := by
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  have h : ((0.427:ℝ)*Real.exp 0.85)^20 ≤ 1 := by
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    rw [show (17:ℝ) = (17:ℕ)*1 by norm_num, Real.exp_nat_mul]
    linarith only [pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 17]
  by_contra! h'
  exact h.not_gt (one_lt_pow₀ h' (by decide))

theorem exp_tilt {x y a : ℝ} (h : a ≤ Real.exp (-y)) (hxy : x ≤ y+1) :
    a*(1+y-x) ≤ Real.exp (-x) := by
  have hh := mul_le_mul h
    (show 1+y-x ≤ Real.exp (y-x) by linarith only [Real.add_one_le_exp (y-x)])
    (by linarith) (Real.exp_pos _).le
  rwa [← Real.exp_add,show -y+(y-x) = -x by ring] at hh

theorem pair_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1.04-0.19*x ≤ 2*Single.F x 0.8 := by
  have hn : 0 ≤ 1-(0.8-x)/4 := by linarith
  unfold Single.F
  by_cases h : x ≤ 0.5
  · have ht := mul_le_mul_of_nonneg_right (exp_tilt (x:=x) exp50 (by linarith)) hn
    linarith only [h,hx,ht,mul_nonneg hx (sub_nonneg.mpr h)]
  have h1 := le_of_not_ge h
  by_cases h2 : x ≤ 0.8
  · have ht := mul_le_mul_of_nonneg_right (exp_tilt (x:=x) exp70 (by linarith)) hn
    linarith only [h1,h2,ht,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have h3 := le_of_not_ge h2
  have ht := mul_le_mul_of_nonneg_right (exp_tilt (x:=x) exp85 (by linarith)) hn
  linarith only [h3,hx',ht,mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hx')]

def rangeCut (p : ℝ) := 0.8+0.85*(1-2/p)

theorem range_limit {p : ℝ} (h : 2 ≤ p) (h' : p ≤ 4) :
    0.8 ≤ rangeCut p ∧ rangeCut p ≤ 1.225 := by
  have hp : 0 < p := by linarith
  unfold rangeCut
  constructor
  · linarith only [div_le_one hp |>.mpr h]
  · linarith only [show 0.5 ≤ 2/p from (le_div_iff₀ hp).mpr (by linarith)]

theorem pair_line {x M p : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : 2 ≤ p) (hp' : p ≤ 4) (hm : M ≤ rangeCut p) :
    1.04-0.19*x ≤ p*Single.F x M := by
  have hn : 0 < p := by linarith
  have hd := (range_limit hp hp').1
  have h1 : Single.F x (rangeCut p) ≤ Single.F x M := by
    unfold Single.F
    linarith only [hm,mul_le_mul_of_nonneg_left hm (Real.exp_pos (-x)).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hn.le)
  have h2 : 2*Single.F x 0.8-(rangeCut p-0.8) ≤ 2*Single.F x (rangeCut p) := by
    unfold Single.F
    linarith only [hd,mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sub_nonneg.mpr hd)]
  have h3 := mul_le_mul_of_nonneg_left ((sub_le_sub (pair_lower hx hx') le_rfl).trans h2) hn.le
  have he : p*(rangeCut p-0.8) = 0.85*(p-2) := by
    rw [rangeCut,add_sub_cancel_left,mul_left_comm,mul_sub,mul_one,mul_div_cancel₀ _ hn.ne']
  linarith only [h3,he,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx')]

end Reservations.Exterior.Controls.Region
